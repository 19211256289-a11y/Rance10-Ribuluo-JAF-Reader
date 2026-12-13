# -*- coding: utf-8 -*-
"""将 jaf-editor 构建并部署后的增量函数写回 alice-tools-0.10.0/out.jam，并完成重建闭环校验。

安全机制：
  1. 写回前预检：核验现有 out.jam 能否以干净基底 clean.ain 无错编译并与之逐字节同步（防覆盖外部未构建改动）；
  2. 原位替换已存在函数的区域（保留原有换行符风格与外部 switch case 标记），
     新增函数（如 new__*.jaf 或 __sys4c_patch_global_init_*）追加到文件末尾；
  3. 重命名追加块中跳转指令（JUMP/IFZ/IFNZ/DG_CALL）的本地地址标签至 0x7a000000+ 空闲区间，避免标签冲突；
  4. 落盘前自动校验：对候选 out.jam 执行两遍 alice 确定性重建（Pass1/Pass2 SHA256 逐字节一致）
     并通过 aincheck.check_rebuilt_ain VM 安全门校验；任一失败即中止且不改磁盘；
  5. 支持 dry_run=True 执行全套预检但不写磁盘；
  6. 落盘时自动备份原 out.jam 与原 Rance10.ain，并使用临时文件 + os.replace 原子替换，
     同时将 Rance10.ain 同步为重建后的确定性产物（消除 sys4c patch 残留的旧代码死副本）。
"""
import os
import re
import time
import shutil
import hashlib
import tempfile
import subprocess
import collections
import ainstr
import aincheck

NOWIN = 0x08000000 if os.name == 'nt' else 0
FUNC_RX = re.compile(r'^FUNC (\d+)\s*$')
MARK_RX = re.compile(r'^\.(?:STR)?(?:CASE|DEFAULT) (\d+)')
SWITCH_RX = re.compile(r'^\t(?:STR)?SWITCH (\d+)')
BRANCH_RX = re.compile(r'^\t(JUMP|IFZ|IFNZ) (0x[0-9a-f]+)$')
DGCALL_RX = re.compile(r'^\t(DG_CALL (?:"[^"]*"|\S+)) (0x[0-9a-f]+)$')


def _sha256(path):
    h = hashlib.sha256()
    with open(path, 'rb') as fh:
        for chunk in iter(lambda: fh.read(1 << 20), b''):
            h.update(chunk)
    return h.hexdigest()


def _run_alice(alice_exe, args):
    p = subprocess.run(
        [alice_exe] + args,
        stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
        creationflags=NOWIN,
    )
    out = p.stdout.decode('utf-8', 'replace')
    if p.returncode != 0:
        raise RuntimeError('alice 执行失败（exit %d）：\n%s' % (p.returncode, out[-1200:]))
    return out


def _header_start(lines, i):
    j = i
    while j > 0 and lines[j - 1].startswith(';'):
        j -= 1
    return j


def _boundary(root_lines, clean_lines):
    n_clean_code = sum(1 for l in clean_lines if l and not l.startswith(';'))
    k = 0
    for i, l in enumerate(root_lines):
        if l and not l.startswith(';'):
            if k == n_clean_code:
                return i
            k += 1
    return None


def run_writeback(alice_exe, clean_ain, deployed_ain, out_jam, backup_dir,
                  dry_run=False, require_synced=True, sync_deployed_ain=True):
    """将 deployed_ain 相对 clean_ain 的增量字节码写回 out.jam，并校验重建闭环。
    返回 (ok: bool, report: str, stats: dict)。"""
    for label, path in [('alice.exe', alice_exe), ('干净基底', clean_ain),
                        ('目标 AIN', deployed_ain), ('out.jam', out_jam)]:
        if not os.path.exists(path):
            return False, '找不到 %s：%s' % (label, path), {}

    inputs = (clean_ain, deployed_ain, out_jam)
    before = tuple(map(_sha256, inputs))
    tmp = tempfile.mkdtemp(prefix='jaf_wb_')
    try:
        # 0. 写回前预检：核验原 out.jam 能否以 clean_ain 无错编译并与之同步
        pre_ain = os.path.join(tmp, 'pre_sync.ain')
        try:
            _run_alice(alice_exe, ['ain', 'edit', '--silent', '-c', out_jam,
                                   '-o', pre_ain, '--output-encoding', 'GBK', clean_ain])
        except RuntimeError as e:
            return False, '写回前预检失败：现有 out.jam 无法基于干净基底编译，已中止写回。\n%s' % e, {}
        clean_sha = _sha256(clean_ain)
        pre_sha = _sha256(pre_ain)
        pre_synced = (pre_sha == clean_sha)
        if require_synced and not pre_synced:
            return False, (
                '写回前预检拦截：现有 out.jam 编译产物（%s）与干净基底 clean.ain（%s）不一致。'
                '说明 out.jam 可能存在尚未构建部署的外部修改；请先同步构建 out.jam 或确认后再写回。'
            ) % (pre_sha[:12], clean_sha[:12]), dict(pre_synced=False, pre_sha=pre_sha, clean_sha=clean_sha)

        root_jam = os.path.join(tmp, 'root.jam')
        clean_jam = os.path.join(tmp, 'clean.jam')
        root_nm = os.path.join(tmp, 'root_nm.jam')
        clean_nm = os.path.join(tmp, 'clean_nm.jam')
        ftxt = os.path.join(tmp, 'funcs.txt')

        _run_alice(alice_exe, ['ain', 'dump', '-c', '--input-encoding', 'GBK', '-o', root_jam, deployed_ain])
        _run_alice(alice_exe, ['ain', 'dump', '-c', '--input-encoding', 'GBK', '-o', clean_jam, clean_ain])
        _run_alice(alice_exe, ['ain', 'dump', '-c', '--no-macros', '--input-encoding', 'GBK', '-o', root_nm, deployed_ain])
        _run_alice(alice_exe, ['ain', 'dump', '-c', '--no-macros', '--input-encoding', 'GBK', '-o', clean_nm, clean_ain])
        _run_alice(alice_exe, ['ain', 'dump', '-f', '--input-encoding', 'GBK', '-o', ftxt, deployed_ain])

        names = {}
        lambdas = set()
        with open(ftxt, encoding='utf-8', errors='replace') as fh:
            for l in fh:
                m = re.match(r'^/\* 0x([0-9a-f]+) \*/\t(.*)$', l.rstrip('\r\n'))
                if m:
                    s = m.group(2)
                    head = s.split('(')[0]
                    n = int(m.group(1), 16)
                    if '<lambda' in head:
                        lambdas.add(n)
                        names[n] = head[head.index(' ') + 1:] if ' ' in head else head
                    else:
                        names[n] = head.split(' ')[-1]

        def is_lambda(n):
            return n in lambdas

        R = open(root_jam, encoding='utf-8', errors='replace').read().replace('\r\n', '\n').split('\n')
        RN = open(root_nm, encoding='utf-8', errors='replace').read().replace('\r\n', '\n').split('\n')
        CN = open(clean_nm, encoding='utf-8', errors='replace').read().replace('\r\n', '\n').split('\n')

        bn = _boundary(RN, CN)
        meta_only = False
        new_blocks = collections.OrderedDict()
        if bn is None:
            c_sec = aincheck._parse_sections(ainstr.load(clean_ain))
            d_sec = aincheck._parse_sections(ainstr.load(deployed_ain))
            meta_delta = (
                len(d_sec['globs']) - len(c_sec['globs']),
                len(d_sec['strts']) - len(c_sec['strts']),
                len(d_sec['enums']) - len(c_sec['enums']),
                len(d_sec['delgs']) - len(c_sec['delgs']),
            )
            if not any(x > 0 for x in meta_delta):
                return False, '目标 AIN 与干净基底相比没有追加新代码或新类型/全局变量，无需写回 out.jam。', {}
            meta_only = True
        if not meta_only:
            m_fn = FUNC_RX.match(RN[bn])
            if not m_fn:
                return False, '追加字节码起点不是 FUNC 指令（行：%r），已中止写回。' % RN[bn], {}
            fno = int(m_fn.group(1))
            occ = sum(1 for l in RN[:bn] if FUNC_RX.match(l) and int(FUNC_RX.match(l).group(1)) == fno)
            hits = [i for i, l in enumerate(R) if FUNC_RX.match(l) and int(FUNC_RX.match(l).group(1)) == fno]
            if occ >= len(hits):
                return False, '无法在宏反汇编结果中定位追加边界（FUNC %d），已中止写回。' % fno, {}
            start = hits[occ]

            funcs = [i for i in range(start, len(R)) if FUNC_RX.match(R[i])]
            tops = [i for i in funcs if not is_lambda(int(FUNC_RX.match(R[i]).group(1)))]
            if not tops or tops[0] != start:
                return False, '追加字节码首个函数不是顶层函数，已中止写回。', {}

            for a, b in zip(tops, tops[1:] + [None]):
                p = int(FUNC_RX.match(R[a]).group(1))
                lo = _header_start(R, a)
                hi = _header_start(R, b) if b is not None else len(R)
                block = R[lo:hi]
                while block and block[-1] == '':
                    block.pop()
                if p in new_blocks:
                    return False, '追加字节码中重复出现函数 FUNC %d，已中止写回。' % p, {}
                new_blocks[p] = block

        O = open(out_jam, 'rb').read().split(b'\n')
        Otext = [l.rstrip(b'\r').decode('utf-8', 'replace') for l in O]

        used = [int(x, 16) for l in Otext for x in re.findall(r'\b0x7a[0-9a-f]{6}\b', l)]
        counter = (max(used) - 0x7a000000 + 1) if used else 0
        renamed_total = 0
        for p, block in list(new_blocks.items()):
            defs = [m.group(1) for m in (re.match(r'^(0x[0-9a-f]+):$', l) for l in block) if m]
            if len(defs) != len(set(defs)):
                return False, 'FUNC %d 存在重复地址标签，已中止写回。' % p, {}
            mp = {}
            for d in defs:
                mp[d] = '0x%x' % (0x7a000000 + counter)
                counter += 1
            out_lines = []
            for l in block:
                m = re.match(r'^(0x[0-9a-f]+):$', l)
                if m:
                    out_lines.append(mp[m.group(1)] + ':')
                    continue
                if l.startswith(('\tJUMP ', '\tIFZ ', '\tIFNZ ', '\tDG_CALL ')):
                    m = BRANCH_RX.match(l) or DGCALL_RX.match(l)
                    if not m or m.group(2) not in mp:
                        return False, 'FUNC %d 中存在无法重映射的地址引用：%s' % (p, l), {}
                    l = '\t%s %s' % (m.group(1), mp[m.group(2)])
                out_lines.append(l)
            new_blocks[p] = out_lines
            renamed_total += len(defs)

        ofuncs = [(i, int(FUNC_RX.match(l).group(1))) for i, l in enumerate(Otext) if FUNC_RX.match(l)]
        where = collections.defaultdict(list)
        for i, n in ofuncs:
            where[n].append(i)

        regions = []
        appended_new = []
        for p in new_blocks:
            locs = where.get(p, [])
            if len(locs) == 0:
                appended_new.append(p)
                continue
            if len(locs) > 1:
                return False, 'out.jam 中存在多个 FUNC %d (%s) 定义，无法安全原位写回。' % (p, names.get(p, '?')), {}
            i = locs[0]
            lo = _header_start(Otext, i)
            nxt = next((j for j, n in ofuncs if j > i and not is_lambda(n)), None)
            hi = _header_start(Otext, nxt) if nxt is not None else len(Otext)
            while hi > lo and Otext[hi - 1] == '':
                hi -= 1
            regions.append((lo, hi, p))

        regions.sort()
        for (a, b, p), (c, d, q) in zip(regions, regions[1:]):
            if b > c:
                return False, '替换区间重叠（FUNC %d 与 FUNC %d），已中止写回。' % (p, q), {}

        # 检查孤儿 lambda 引用
        def orphan_lambdas(lo, hi, p):
            new_set = {int(FUNC_RX.match(l).group(1)) for l in new_blocks[p] if FUNC_RX.match(l)}
            out = []
            j = lo
            while j < hi:
                m = FUNC_RX.match(Otext[j])
                if m and int(m.group(1)) not in new_set and int(m.group(1)) != p:
                    n = int(m.group(1))
                    if not is_lambda(n):
                        raise RuntimeError('FUNC %d 区域内包含非 lambda 函数 %d' % (p, n))
                    a = _header_start(Otext, j)
                    depth, b = 1, None
                    for k in range(j + 1, hi):
                        if FUNC_RX.match(Otext[k]):
                            depth += 1
                        elif Otext[k].startswith('ENDFUNC'):
                            depth -= 1
                            if depth == 0:
                                b = k
                                break
                    if b is None:
                        raise RuntimeError('lambda %d 缺少 ENDFUNC' % n)
                    out.append((n, a, b))
                    j = b + 1
                    continue
                j += 1
            return out

        orphans = {p: orphan_lambdas(lo, hi, p) for lo, hi, p in regions}
        want = {n for v in orphans.values() for n, _, _ in v}
        refs = set()
        if want:
            push_rx = re.compile(r'^\tPUSH (\d+)$')
            inside = [False] * len(Otext)
            for lo, hi, _ in regions:
                for k in range(lo, hi):
                    inside[k] = True
            for k, l in enumerate(Otext):
                if not inside[k]:
                    m = push_rx.match(l)
                    if m and int(m.group(1)) in want:
                        refs.add(int(m.group(1)))
            for blk in new_blocks.values():
                for l in blk:
                    m = push_rx.match(l)
                    if m and int(m.group(1)) in want:
                        refs.add(int(m.group(1)))

        pieces = []
        pos = 0
        for lo, hi, p in regions:
            pieces.extend(O[pos:lo])
            own = {int(m.group(1)) for m in (SWITCH_RX.match(l) for l in Otext[lo:hi]) if m}
            foreign = [l for l in Otext[lo:hi] if MARK_RX.match(l) and int(MARK_RX.match(l).group(1)) not in own]
            block = list(new_blocks[p])
            if foreign:
                k = next(i for i, l in enumerate(block) if FUNC_RX.match(l))
                block[k + 1:k + 1] = foreign
            pieces.extend(l.encode('utf-8') for l in block)
            for n, a, b in orphans[p]:
                if n in refs:
                    lab = '0x%x' % (0x7a000000 + counter)
                    counter += 1
                    pieces.append(('\tJUMP ' + lab).encode('utf-8'))
                    pieces.extend(O[a:b + 1])
                    pieces.append((lab + ':').encode('utf-8'))
            pos = hi
        pieces.extend(O[pos:])
        for p in appended_new:
            pieces.append(b'')
            pieces.extend(l.encode('utf-8') for l in new_blocks[p])
        if O and O[-1] == b'' and pieces and pieces[-1] != b'':
            pieces.append(b'')

        cand_jam = os.path.join(tmp, 'candidate_out.jam')
        with open(cand_jam, 'wb') as fh:
            fh.write(b'\n'.join(pieces))

        # 落盘前重建复核：Pass1（基于 deployed_ain 重建）+ Pass2（二次确定性核验）+ VM 安全门校验
        rebuilt1 = os.path.join(tmp, 'rebuilt_pass1.ain')
        rebuilt2 = os.path.join(tmp, 'rebuilt_pass2.ain')
        try:
            _run_alice(alice_exe, ['ain', 'edit', '--silent', '-c', cand_jam,
                                   '-o', rebuilt1, '--output-encoding', 'GBK', deployed_ain])
            _run_alice(alice_exe, ['ain', 'edit', '--silent', '-c', cand_jam,
                                   '-o', rebuilt2, '--output-encoding', 'GBK', rebuilt1])
        except RuntimeError as e:
            return False, '写回后 alice 重建复核失败（未修改 out.jam / Rance10.ain）：\n%s' % e, {}

        sha1 = _sha256(rebuilt1)
        sha2 = _sha256(rebuilt2)
        if sha1 != sha2:
            return False, (
                '写回后 alice 两次重建结果不一致（Pass1=%s vs Pass2=%s），已中止落盘！'
            ) % (sha1[:16], sha2[:16]), {}

        touched_ids = list(new_blocks.keys())
        gate_ok, gate_rep, gate_stats = aincheck.check_rebuilt_ain(clean_ain, deployed_ain, rebuilt1, touched_ids)
        if not gate_ok:
            return False, '写回后重建 AIN 未通过安全门校验（未修改 out.jam / Rance10.ain）：\n' + gate_rep, {}

        replaced_names = [names.get(p, 'FUNC %d' % p) for _, _, p in regions]
        added_names = [names.get(p, 'FUNC %d' % p) for p in appended_new]
        stats = dict(
            replaced=len(regions),
            appended=len(appended_new),
            labels_renamed=renamed_total,
            replaced_names=replaced_names,
            added_names=added_names,
            pre_synced=pre_synced,
            deterministic=True,
            rebuilt_sha=sha1,
            gate_report=gate_rep,
            gate_stats=gate_stats,
        )
        if dry_run:
            rep = (
                '写回预演通过（未修改磁盘）：\n'
                '  原位替换 %d 个函数：%s\n'
                '  末尾追加 %d 个新函数：%s\n'
                '  重映射标签 %d 个；alice 两遍确定性重建 SHA256=%s\n'
                '  %s'
            ) % (
                len(regions), '、'.join(replaced_names) or '无',
                len(appended_new), '、'.join(added_names) or '无',
                renamed_total, sha1[:16], gate_rep,
            )
            return True, rep, stats

        os.makedirs(backup_dir, exist_ok=True)
        ts = time.strftime('%Y%m%d-%H%M%S')
        bak_jam = os.path.join(backup_dir, 'out.%s.jam' % ts)
        shutil.copyfile(out_jam, bak_jam)
        tmp_dst = out_jam + '.jaf_editor_wb_tmp'
        shutil.copyfile(cand_jam, tmp_dst)
        if tuple(map(_sha256, inputs)) != before:
            os.remove(tmp_dst)
            return False, '写回验证期间 AIN 或 out.jam 已被修改，已取消写回。', {}
        os.replace(tmp_dst, out_jam)
        stats['out_backup'] = os.path.basename(bak_jam)

        ain_sync_line = ''
        if sync_deployed_ain:
            bak_ain = os.path.join(backup_dir, 'Rance10.pre-wb.%s.ain' % ts)
            shutil.copyfile(deployed_ain, bak_ain)
            tmp_ain_dst = deployed_ain + '.jaf_editor_wb_tmp'
            shutil.copyfile(rebuilt1, tmp_ain_dst)
            os.replace(tmp_ain_dst, deployed_ain)
            stats['ain_backup'] = os.path.basename(bak_ain)
            ain_sync_line = '\n  已同步 Rance10.ain 为 alice 确定性重建产物（SHA256 %s，旧副本备份至 backup\\%s）' % (
                sha1, os.path.basename(bak_ain))

        rep = (
            '已写回 alice-tools-0.10.0\\out.jam 并完成重建复核：\n'
            '  原位替换 %d 个函数：%s\n'
            '  末尾追加 %d 个新函数：%s\n'
            '  重映射跳转标签 %d 个；原 out.jam 已备份至 backup\\%s'
            '%s\n'
            '  %s'
        ) % (
            len(regions), '、'.join(replaced_names) or '无',
            len(appended_new), '、'.join(added_names) or '无',
            renamed_total, os.path.basename(bak_jam),
            ain_sync_line, gate_rep,
        )
        return True, rep, stats
    finally:
        shutil.rmtree(tmp, ignore_errors=True)


if __name__ == '__main__':
    import sys
    if len(sys.argv) < 5:
        print('Usage: python writeback_outjam.py <alice.exe> <clean.ain> <deployed.ain> <out.jam> [backup_dir] [--dry-run] [--allow-unsynced] [--no-sync-ain]')
        sys.exit(2)
    flags = {a for a in sys.argv[1:] if a.startswith('--')}
    pos_args = [a for a in sys.argv[1:] if not a.startswith('--')]
    bdir = pos_args[4] if len(pos_args) > 4 else os.path.join(os.path.dirname(os.path.abspath(__file__)), 'backup')
    ok, rep, _ = run_writeback(
        pos_args[0], pos_args[1], pos_args[2], pos_args[3], bdir,
        dry_run='--dry-run' in flags,
        require_synced='--allow-unsynced' not in flags,
        sync_deployed_ain='--no-sync-ain' not in flags,
    )
    print(rep)
    sys.exit(0 if ok else 1)
