# -*- coding: utf-8 -*-
"""兰斯10 JAF 编辑器（本地网页）。

  python server.py [端口]          默认 8790，只监听 127.0.0.1

工作方式：
  - 「干净基底」= 常规流程（out.jam → alice）产出的 Rance10.ain。编辑器每次都在它上面
    重新应用 patches\\*.jaf，所以反复构建不会让文件越长越大。
  - 根目录 AIN 如果被常规流程更新过（哈希既不是上次部署的、也不是当前基底），
    先阻止写入，明确刷新工程时才使用新的干净基底。
  - 工程（work\\src_sj）是干净基底的反编译结果，只用来提供声明和原始源码。
"""
import sys, os, re, json, time, shutil, struct, zlib, hashlib, subprocess, threading, traceback
import tempfile
from http.server import ThreadingHTTPServer, BaseHTTPRequestHandler
from urllib.parse import urlparse, parse_qs

ED = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(ED)
sys.path.insert(0, ED)
import ainstr
import aincheck
import jam_normalize
import writeback_outjam
import ide_symbols
import workspace_zones

WORK = os.path.join(ED, 'work')
BIN = os.path.join(ED, 'bin')
PATCHES = os.path.join(ED, 'patches')
STORY_PATCHES = os.path.join(PATCHES, 'story')
BUILD = os.path.join(ED, 'build')
BACKUP = os.path.join(ED, 'backup')
VENDOR = os.path.join(ED, 'vendor')
VERIFIED = os.path.join(ED, 'verified.json')
LEDGER = workspace_zones.VerificationLedger(VERIFIED)
ZONE_OVERRIDES_FILE = os.path.join(ED, 'zone_overrides.json')
ZONE_OVERRIDES = workspace_zones.ZoneOverrides(ZONE_OVERRIDES_FILE)
GAME_EX = os.path.join(ROOT, 'Rance10EX.ex')
GAME_AIN = os.path.join(ROOT, 'Rance10.ain')
ALICE_DIR = os.path.join(ROOT, 'alice-tools-0.10.0')
ALICE = os.path.join(ALICE_DIR, 'alice.exe')
OUT_JAM = os.path.join(ALICE_DIR, 'out.jam')
SYS4C = os.path.join(BIN, 'sys4c.exe')
SYS4DC = os.path.join(BIN, 'sys4dc.exe')
SRC = os.path.join(WORK, 'src_sj')
PJE = os.path.join(SRC, 'norm.sj.pje')
STATE = os.path.join(WORK, 'state.json')
CHARMAP = os.path.join(WORK, 'charmap.json')
CLEAN = os.path.join(WORK, 'clean.ain')
BASE_SJ = os.path.join(WORK, 'base.sj.ain')
NORM_SJ = os.path.join(WORK, 'norm.sj.ain')
ROUNDTRIP = os.path.join(WORK, 'roundtrip.json')

for d in (WORK, PATCHES, BUILD, BACKUP):
    os.makedirs(d, exist_ok=True)

LOCK = threading.Lock()
NOWIN = 0x08000000 if os.name == 'nt' else 0
# 路线 A：默认只读浏览/搜索/注释模式，禁用构建、部署与代码修改，避免覆盖 out.jam 主流程产物。
# 后续适配路线 B 时可设置环境变量 JAF_EDITOR_WRITE=1 启用写入。
READ_ONLY = os.environ.get('JAF_EDITOR_WRITE') != '1'
READ_ONLY_MSG = ('当前为只读浏览模式（路线 A），已禁用构建、部署与代码修改，避免覆盖 out.jam 主流程产物；'
                 '仅支持浏览、搜索、大纲/字节码对照与保存纯注释。')


# ----------------------------------------------------------------- 小工具

_SHA_CACHE = {}


def sha256(path):
    h = hashlib.sha256()
    with open(path, 'rb') as f:
        for chunk in iter(lambda: f.read(1 << 20), b''):
            h.update(chunk)
    return h.hexdigest()


def sha256_cached(path):
    if not path or not os.path.isfile(path):
        return ''
    try:
        st = os.stat(path)
        sig = (st.st_mtime_ns, st.st_size, st.st_ino, st.st_ctime_ns)
    except OSError:
        return ''
    ent = _SHA_CACHE.get(path)
    if ent and ent[0] == sig:
        return ent[1]
    try:
        h = sha256(path)
    except OSError:
        return ''
    _SHA_CACHE[path] = (sig, h)
    return h


def current_compiler_sha():
    """组合 sys4c.exe 与 sys4dc.exe 哈希，任一编译器变更都会触发台账自动复验。"""
    s4c = sha256_cached(SYS4C)
    s4dc = sha256_cached(SYS4DC)
    if not s4c or not s4dc:
        return ''
    return 'sys4c:%s+sys4dc:%s' % (s4c[:16], s4dc[:16])


def current_verify_env():
    return dict(
        ex_sha=sha256_cached(GAME_EX), base_sha=sha256_cached(CLEAN),
        compiler_sha=current_compiler_sha(),
    )


def load_state():
    try:
        return json.load(open(STATE, encoding='utf-8'))
    except Exception:
        return {}


def save_state(st):
    atomic_text(STATE, json.dumps(st, ensure_ascii=False, indent=1))


def atomic_text(path, text):
    os.makedirs(os.path.dirname(path), exist_ok=True)
    tmp = tempfile.NamedTemporaryFile(mode='w', dir=os.path.dirname(path),
                                      encoding='utf-8', newline='\n', delete=False)
    try:
        with tmp:
            tmp.write(text)
        os.replace(tmp.name, path)
    finally:
        if os.path.exists(tmp.name):
            os.remove(tmp.name)


def run(cmd, cwd=None, timeout=600, env_extra=None):
    env = dict(os.environ)
    env['PATH'] = BIN + os.pathsep + env.get('PATH', '')
    if env_extra:
        env.update(env_extra)
    p = subprocess.run(cmd, cwd=cwd, env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                       timeout=timeout, creationflags=NOWIN)
    return p.returncode, p.stdout.decode('utf-8', 'replace')


def game_running():
    try:
        out = subprocess.run(['tasklist', '/FI', 'IMAGENAME eq Rance10.exe'], stdout=subprocess.PIPE,
                             creationflags=NOWIN).stdout.decode('mbcs', 'replace')
        return 'Rance10.exe' in out
    except Exception:
        return False


# ----------------------------------------------------------------- 字符映射（GBK <-> 替身 SJIS）
# sys4c/sys4dc 只认 Shift_JIS。AIN 里的每个非 ASCII 字符一一对应到一个 JIS 汉字；
# 映射表只增不改，这样旧工程和新基底始终用同一套对应关系。

_POOL = None


def pool():
    global _POOL
    if _POOL is None:
        _POOL = ainstr.kanji_pool()
    return _POOL


def load_map():
    try:
        return json.load(open(CHARMAP, encoding='utf-8'))
    except Exception:
        return {}


def extend_map(fwd, chars):
    """给 chars 里还没有映射的字符分配替身。返回是否有新增。"""
    new = sorted(c for c in set(chars) if ord(c) > 0x7F and c not in fwd)
    if not new:
        return False
    used = set(fwd.values())
    poolset = set(pool())
    free = (p for p in pool() if p not in used and p not in fwd)
    for c in new:
        if c in poolset and c not in used:
            fwd[c] = c
        else:
            p = next(free)
            while p in used or p in fwd or p in new:
                p = next(free)
            fwd[c] = p
        used.add(fwd[c])
    json.dump(fwd, open(CHARMAP, 'w', encoding='utf-8'), ensure_ascii=False, indent=0)
    return True


def to_sj(text, fwd):
    extend_map(fwd, text)
    return ''.join(fwd.get(c, c) for c in text)


def from_sj(text, fwd):
    rev = getattr(from_sj, '_rev', None)
    if rev is None or from_sj._n != len(fwd):
        rev = {ord(v): k for k, v in fwd.items() if k != v}
        from_sj._rev, from_sj._n = rev, len(fwd)
    return text.translate(rev)


def write_ain(path, buf):
    c = zlib.compress(buf, 6)
    with open(path, 'wb') as f:
        f.write(b'AI2\0\0\0\0\0' + struct.pack('<ii', len(buf), len(c)) + c)


def remap_ain(src, dst, fwd):
    """GBK 的 AIN -> 替身 SJIS 的 AIN。"""
    buf = ainstr.load(src)
    tok, info, sizefix = ainstr.parse(buf)
    strs = [(i, ainstr.decode_src(b)) for i, (k, b) in enumerate(tok) if k not in (None, 'size')]
    extend_map(fwd, {c for _, s in strs for c in s})
    for i, s in strs:
        tok[i][1] = ''.join(fwd.get(c, c) for c in s).encode('cp932')
    write_ain(dst, ainstr.serialize(tok, sizefix))


def back_ain(src, dst, fwd):
    """替身 SJIS 的 AIN -> GBK 的 AIN。"""
    rev = {v: k for k, v in fwd.items()}
    buf = ainstr.load(src)
    tok, info, sizefix = ainstr.parse(buf)
    for t in tok:
        if t[0] in (None, 'size'):
            continue
        s = t[1].decode('cp932')
        t[1] = ainstr.encode_src(''.join(rev.get(c, c) for c in s))
    write_ain(dst, ainstr.serialize(tok, sizefix))


# ----------------------------------------------------------------- 基底管理

def forget_build(st):
    for k in list(st):
        if k.startswith('build_'):
            del st[k]


def project_problem(st, body=None):
    """Never rebase during a status poll, edit, check, build or deploy."""
    if not os.path.isfile(PJE) and not os.path.isfile(CLEAN) and not st.get('clean_sha'):
        return '尚未初始化反编译工程，请先点右上角「刷新工程」。'
    try:
        st['root_sha'] = sha256(GAME_AIN)
        if st['root_sha'] not in (st.get('clean_sha'), st.get('deployed_sha')):
            return '根目录 AIN 已被外部更新，请先刷新工程，再核对补丁冲突并重新构建。'
        if not os.path.isfile(PJE) or st.get('project_sha') != st.get('clean_sha'):
            return '反编译工程与基底不同步，请先刷新工程。'
        if sha256(CLEAN) != st.get('clean_sha'):
            return 'clean.ain 已改变，请先刷新工程。'
    except OSError as e:
        return '无法校验工程基底，请检查文件并刷新工程：%s' % e
    if body and body.get('version') is not None and body['version'] != INDEX.version:
        return '标签页来自旧工程，请保留草稿，重新打开函数后合并修改。'
    return ''


def sync_clean(st):
    """Only an explicit refresh may adopt a different root AIN."""
    root_sha = sha256(GAME_AIN)
    clean_ok = os.path.isfile(CLEAN) and sha256(CLEAN) == st.get('clean_sha')
    if root_sha == st.get('deployed_sha') and root_sha != st.get('clean_sha') and not clean_ok:
        raise RuntimeError('已部署补丁的原始基底缺失或损坏，请先从备份恢复 clean.ain。')
    changed = not clean_ok or root_sha not in (st.get('deployed_sha'), st.get('clean_sha'))
    if changed:
        tmp = CLEAN + '.refresh'
        shutil.copyfile(GAME_AIN, tmp)
        if sha256(tmp) != root_sha or sha256(GAME_AIN) != root_sha:
            raise RuntimeError('刷新期间根目录 AIN 发生变化，请重新刷新。')
        os.replace(tmp, CLEAN)
        st['clean_sha'] = root_sha
        st.pop('base_sj_of', None)
        st.pop('project_sha', None)
    if changed or root_sha == st.get('clean_sha'):
        for k in list(st):
            if k.startswith('deployed_'):
                del st[k]
    st['root_sha'] = root_sha
    forget_build(st)
    save_state(st)
    return changed


def ensure_base_sj(st, fwd):
    if st.get('base_sj_of') != st['clean_sha'] or not os.path.exists(BASE_SJ):
        remap_ain(CLEAN, BASE_SJ, fwd)
        st['base_sj_of'] = st['clean_sha']
        save_state(st)


def refresh_project(st, log):
    """从干净基底重新反编译出工程。"""
    fwd = load_map()
    t0 = time.time()
    jam = os.path.join(WORK, 'clean.jam')
    norm_jam = os.path.join(WORK, 'norm.jam')
    norm_ain = os.path.join(WORK, 'norm.ain')
    norm_sj = os.path.join(WORK, 'norm.sj.ain')
    code, out = run([ALICE, 'ain', 'dump', '-c', '--input-encoding', 'GBK', '-o', jam, CLEAN])
    if code != 0 or not os.path.exists(jam):
        raise RuntimeError('alice 反汇编失败：\n' + out[-800:])
    log('反汇编完成 %.0fs' % (time.time() - t0))
    jam_normalize.main(jam, norm_jam)
    log('结构规整完成 %.0fs' % (time.time() - t0))
    code, out = run([ALICE, 'ain', 'edit', '--silent', '-c', norm_jam, '-o', norm_ain,
                     '--output-encoding', 'GBK', CLEAN])
    if code != 0 or not os.path.exists(norm_ain):
        raise RuntimeError('alice 汇编失败：\n' + out[-800:])
    remap_ain(norm_ain, norm_sj, fwd)
    tmp = SRC + '.new'
    shutil.rmtree(tmp, ignore_errors=True)
    code, out = run([SYS4DC, '--continue-on-error', '-o', tmp, norm_sj])
    if code != 0 or not os.path.exists(os.path.join(tmp, 'norm.sj.pje')):
        raise RuntimeError('sys4dc 反编译失败：\n' + from_sj(out[-1500:], fwd))
    # 不要求在行首：前一条诊断信息有时不带换行
    failed = len(re.findall(r'Error while decompiling function', out))
    with INDEX.lock:
        shutil.rmtree(SRC, ignore_errors=True)
        os.rename(tmp, SRC)
        INDEX.clear()
    for f in (jam, norm_jam):
        try:
            os.remove(f)
        except OSError:
            pass
    st['project_sha'] = st['clean_sha']
    st['project_revision'] = time.time_ns()
    st['project_failed'] = failed
    st['project_time'] = time.strftime('%Y-%m-%d %H:%M:%S')
    save_state(st)
    INDEX.clear()
    log('反编译完成 %.0fs，%d 个函数无法反编译' % (time.time() - t0, failed))
    try:
        rt = verify_roundtrip()
        if rt:
            s = rt['summary']
            log('往返验证完成 %.0fs：%d 个函数原样重编译后与原版等价，%d 个不一致，%d 个含暂不支持的写法'
                % (time.time() - t0, s.get('ok', 0), s.get('diff', 0), s.get('fail', 0)))
    except Exception as e:  # 验证失败不影响工程本身
        log('往返验证没有完成：%s' % e)
    INDEX.clear()


def verify_roundtrip():
    """比较器按 main.inc 声明顺序输出 FUNC 身份。校验完整性后才发布标签。"""
    if not (os.path.exists(NORM_SJ) and os.path.exists(PJE)):
        return None
    fwd = load_map()
    target = None
    for name in sorted(os.listdir(SRC)):
        if not name.endswith('.jaf') or name in ('classes.jaf', 'globals.jaf', 'constants.jaf'):
            continue
        m = re.search(r'^void ([A-Za-z_]\w*)\(\)\n\{', open(os.path.join(SRC, name), encoding='utf-8').read(), re.M)
        if m:
            target = m.group(1)
            break
    if not target:
        return None
    tmp = os.path.join(WORK, 'roundtrip.tmp.ain')
    code, out = run([SYS4C, 'patch', PJE, target, '--base-ain', NORM_SJ, '-o', tmp], cwd=WORK,
                    env_extra={'SYS4C_COMPARE': '1', 'SYS4C_VERIFY_REPORT': '1',
                               'SYS4C_COMPARE_INDEX': '1'})
    out = from_sj(out, fwd)
    if code:
        raise RuntimeError('往返比较失败：' + out[-500:])
    unverified, summary, entries = {}, None, []
    for line in out.split('\n'):
        p = line.rstrip('\r').split('\t')
        if p[0] == 'INDEX' and len(p) == 3:
            entries.append((int(p[1]), p[2]))
        elif p[0] in ('DIFF', 'FAIL') and len(p) >= 3:
            if not entries or entries[-1][1] != p[1]:
                raise RuntimeError('比较报告缺少匹配的 FUNC 编号，请更新 sys4c 后刷新。')
            unverified[str(entries[-1][0])] = ('diff' if p[0] == 'DIFF' else
                'fail: ' + re.sub(r'\s+Called from.*$', '', p[2])[:200])
        elif p[0] == 'SUMMARY':
            kv = dict(x.split('=', 1) for x in p[1:] if '=' in x)
            summary = dict(ok=int(kv.get('match', 0)) + int(kv.get('equiv', 0)) + int(kv.get('release', 0)),
                           exact=int(kv.get('match', 0)), diff=int(kv.get('diff', 0)), fail=int(kv.get('fail', 0)))
    if summary is None:
        raise RuntimeError('比对没有输出结果：' + out[-300:])
    INDEX.load()
    with open(os.path.join(SRC, 'main.inc'), encoding='utf-8') as inc:
        order = {f: i for i, f in enumerate(re.findall(r'"([^"]+\.jaf)"', inc.read()))}
    funcs = sorted((f for f in INDEX.funcs if not f['stub']),
                   key=lambda f: (order[f['file']], f['start']))
    ids = [None] * len(INDEX.funcs)
    if (len(entries) != len(funcs) or len(set(i for i, _ in entries)) != len(entries)
            or len(entries) != summary['ok'] + summary['diff'] + summary['fail']
            or len(unverified) != summary['diff'] + summary['fail']):
        raise RuntimeError('比较报告的 FUNC 编号不完整或重复，请检查编译器版本。')
    for (num, name), f in zip(entries, funcs):
        if num < 0 or name not in mangled_names(f):
            raise RuntimeError('FUNC 映射不一致：%d %s / %s' % (num, name, f['sig']))
        ids[f['id']] = num
    st = load_state()
    rt = dict(time=time.strftime('%Y-%m-%d %H:%M:%S'), summary=summary, by_func=unverified,
              func_ids=ids, project_sha=st['project_sha'], revision=st['project_revision'])
    atomic_text(ROUNDTRIP, json.dumps(rt, ensure_ascii=False))
    try:
        os.remove(tmp)
    except OSError:
        pass
    return rt


def load_roundtrip():
    try:
        with open(ROUNDTRIP, encoding='utf-8') as fh:
            rt = json.load(fh)
        st = load_state()
        if (rt.get('revision') and rt['revision'] == st.get('project_revision')
                and rt.get('project_sha') == st.get('project_sha')):
            return rt
    except Exception:
        return None


# ----------------------------------------------------------------- 源码索引

class Index:
    def __init__(self):
        self.clear()

    def clear(self):
        if not hasattr(self, 'lock'):
            self.lock = threading.RLock()
        with self.lock:
            self.funcs = None      # list of dict
            self.files = {}        # relpath -> list of lines（中文）
            self.lower = None      # relpath -> 全文小写（代码搜索用）
            self.by_file = None    # relpath -> [f, ...]
            self.by_ikey = {}      # identity_key -> f
            self.by_func_no = {}   # func_no -> f
            self.by_name = {}      # name -> [f, ...]
            self.version = time.time()
            SYMBOLS.invalidate()

    def load(self):
        if self.funcs is not None:
            return
        with self.lock:
            if self.funcs is None:
                self._load()

    def _load(self):
        fwd = load_map()
        funcs = []
        files = {}
        if not os.path.isdir(SRC):
            self.funcs, self.files = [], {}
            return
        skip = {'classes.jaf', 'globals.jaf', 'constants.jaf'}
        for name in sorted(os.listdir(SRC), key=lambda s: (len(s), s)):
            if not name.endswith('.jaf') or name in skip:
                continue
            text = from_sj(open(os.path.join(SRC, name), encoding='utf-8').read(), fwd)
            lines = text.split('\n')
            files[name] = lines
            i, n = 0, len(lines)
            while i < n:
                l = lines[i]
                if l and l[0] not in '\t }{/#' and l.endswith(')') and i + 1 < n and lines[i + 1] == '{':
                    j = i + 2
                    while j < n and lines[j] != '}':
                        j += 1
                    fn = func_name(l)
                    if fn:
                        funcs.append(dict(name=fn, sig=l, file=name, start=i, end=j, stub=False))
                    i = j + 1
                    continue
                if l and l[0] not in '\t }{/#' and l.endswith(');') and '(' in l:
                    fn = func_name(l[:-1])
                    if fn:
                        funcs.append(dict(name=fn, sig=l[:-1], file=name, start=i, end=i, stub=True))
                i += 1
        # 同名（重载/成对的访问器）编号，以及同签名（const / 非 const 成对方法）序号
        seen = {}
        seen_sig = {}
        for k, f in enumerate(funcs):
            f['id'] = k
            key = f['name']
            f['ord'] = seen.get(key, 0)
            seen[key] = f['ord'] + 1
            pkey = sig_param_key(f['sig'])
            f['sig_key'] = pkey
            skey = (key, pkey)
            f['sig_ord'] = seen_sig.get(skey, 0)
            seen_sig[skey] = f['sig_ord'] + 1
        for f in funcs:
            f['dup'] = seen[f['name']] > 1
            f['twin'] = seen_sig[(f['name'], f['sig_key'])] > 1
        self.sig_set = set(seen_sig.keys())
        # 往返验证：None=没有数据或没有函数体，'ok'=原样重编译后与原版等价，
        # 'diff'=不一致，'fail: ...'=含编译器暂不支持的写法
        rt = load_roundtrip()
        ids = rt['func_ids'] if rt and len(rt['func_ids']) == len(funcs) else None
        ov_map = ZONE_OVERRIDES.get_map()
        for f in funcs:
            num = ids[f['id']] if ids and not f['stub'] else None
            f['func_no'] = num
            f['rt'] = rt['by_func'].get(str(num), 'ok') if num is not None else None
            f['identity_key'] = workspace_zones.func_identity_key(f)
            f['zone'] = workspace_zones.classify_function(f, overrides=ov_map)
            f['zone_overridden'] = f['identity_key'] in ov_map
        self.files = files
        self.funcs = funcs
        self.by_ikey = {f['identity_key']: f for f in funcs}
        self.by_func_no = {f['func_no']: f for f in funcs if f.get('func_no') is not None}
        by_name = {}
        for f in funcs:
            by_name.setdefault(f['name'], []).append(f)
        self.by_name = by_name
        self.version = time.time()

    def source(self, f):
        return '\n'.join(self.files[f['file']][f['start']:f['end'] + 1])

    def load_lower(self):
        """代码搜索用：每个文件的小写全文，和文件 -> 函数表。"""
        self.load()
        if self.lower is not None:
            return
        with self.lock:
            if self.lower is None:
                by_file = {}
                for f in self.funcs:
                    by_file.setdefault(f['file'], []).append(f)
                self.by_file = by_file
                self.lower = {name: '\n'.join(lines).lower() for name, lines in self.files.items()}

    # 字节码对照：优先读 alice-tools-0.10.0\out.jam；若不存在（例如纯玩家环境），自动按需从干净基底反汇编到 work\base.jam。
    jam = None
    jam_path = None
    jam_mtime = None
    jam_lock = threading.Lock()

    def _resolve_jam_path(self):
        if os.path.exists(OUT_JAM):
            return OUT_JAM
        base_jam = os.path.join(WORK, 'base.jam')
        if os.path.exists(CLEAN):
            clean_mtime = os.path.getmtime(CLEAN)
            if not os.path.exists(base_jam) or os.path.getmtime(base_jam) < clean_mtime:
                tmp_jam = base_jam + '.tmp'
                code, _ = run([ALICE, 'ain', 'dump', '-c', '--input-encoding', 'GBK', '-o', tmp_jam, CLEAN])
                if code == 0 and os.path.exists(tmp_jam):
                    os.replace(tmp_jam, base_jam)
                elif os.path.exists(tmp_jam):
                    try:
                        os.remove(tmp_jam)
                    except OSError:
                        pass
            if os.path.exists(base_jam):
                return base_jam
        return None

    def load_jam(self):
        jpath = self._resolve_jam_path()
        try:
            mtime = os.path.getmtime(jpath) if jpath else None
        except OSError:
            mtime = None
        if self.jam is not None and jpath == self.jam_path and mtime == self.jam_mtime:
            return
        with self.jam_lock:
            jpath = self._resolve_jam_path()
            try:
                mtime = os.path.getmtime(jpath) if jpath else None
            except OSError:
                mtime = None
            if self.jam is not None and jpath == self.jam_path and mtime == self.jam_mtime:
                return
            idx = {}
            if jpath and mtime is not None:
                host = None        # (name, start_no, start_off)
                lam = None
                block = []         # contiguous ';' lines: (no, off, text)
                off = 0
                no = 0

                def close(ent, end):
                    if ent is not None:
                        idx.setdefault(ent[0], (ent[1], ent[2], end))

                with open(jpath, 'rb') as fh:
                    for no, raw in enumerate(fh):
                        if raw.startswith(b';'):
                            block.append((no, off, raw))
                        elif raw.startswith(b'FUNC ') and block:
                            names = [t for _, _, t in block
                                     if not t.startswith((b'; ARG ', b'; VAR ', b'; RETURN:'))]
                            if names:
                                name = names[-1][1:].decode('utf-8', 'replace').strip().strip('"')
                                b_no, b_off = block[0][0], block[0][1]
                                close(lam, b_off)
                                lam = None
                                if '<lambda' in name:
                                    lam = (name, b_no, b_off)
                                else:
                                    close(host, b_off)
                                    host = (name, b_no, b_off)
                            block = []
                        else:
                            block = []
                            if raw.startswith(b'ENDFUNC') and lam is not None:
                                close(lam, off + len(raw))
                                lam = None
                            elif raw.startswith(b'EOF'):
                                close(lam, off)
                                close(host, off)
                                lam = host = None
                        off += len(raw)
                close(lam, off)
                close(host, off)
            self.jam, self.jam_path, self.jam_mtime = idx, jpath, mtime


SYMBOLS = ide_symbols.SymbolIndex()
INDEX = Index()


def ensure_symbols():
    INDEX.load()
    SYMBOLS.ensure(SRC, INDEX.funcs, from_sj, load_map(), new_patches=_new_patch_list_safe())
    return SYMBOLS


def parse_diagnostics(out_text):
    """从 sys4c 输出中提取结构化诊断信息 [{target, line, col, end_col, message}] 供行内波浪线与问题面板跳转。"""
    diags = []
    if not out_text:
        return diags
    lines = out_text.split('\n')
    rx1 = re.compile(r'【([^】]+)】:(\d+)(?::(\d+)(?:-(\d+))?)?:\s*(.+)$')
    rx2 = re.compile(r'【([^】]+)】.*?(?:line|第)\s*(\d+)\s*行?[:：]?\s*(.*)$', re.I)
    for idx, ln in enumerate(lines):
        m = rx1.search(ln)
        if m:
            msg = m.group(5).strip()
            # 紧跟的下一行如果是具体错误说明（如 "Undefined variable: ..."），合并进来
            if not msg and idx + 1 < len(lines):
                msg = lines[idx + 1].strip()
            diags.append(dict(
                target=m.group(1),
                line=int(m.group(2)),
                col=int(m.group(3)) if m.group(3) else 1,
                end_col=int(m.group(4)) if m.group(4) else 0,
                message=msg or ln.strip(),
            ))
            continue
        m2 = rx2.search(ln)
        if m2:
            diags.append(dict(
                target=m2.group(1),
                line=int(m2.group(2)),
                col=1,
                end_col=0,
                message=(m2.group(3) or ln).strip(),
            ))
    return diags


def func_name(sig):
    """函数签名行里的限定名（`<...>` 内的空格和括号不算分隔）。"""
    depth = 0
    paren = -1
    for i, ch in enumerate(sig):
        if ch == '<':
            depth += 1
        elif ch == '>':
            depth = max(0, depth - 1)
        elif ch == '(' and depth == 0:
            paren = i
            break
    if paren <= 0:
        return None
    depth = 0
    start = 0
    for i in range(paren - 1, -1, -1):
        ch = sig[i]
        if ch == '>':
            depth += 1
        elif ch == '<':
            depth -= 1
        elif ch == ' ' and depth == 0:
            start = i + 1
            break
    name = sig[start:paren]
    return name or None


def sig_param_key(sig):
    """提取函数签名的规范化参数类型列表（与 sys4c patch.ml 的 function_key 对应），用于区分 const / 非 const 成对重载。"""
    rp = sig.rfind(')')
    if rp < 0:
        return ''
    depth = 0
    lp = -1
    for i in range(rp, -1, -1):
        if sig[i] == ')':
            depth += 1
        elif sig[i] == '(':
            depth -= 1
            if depth == 0:
                lp = i
                break
    if lp < 0:
        return ''
    inner = sig[lp + 1:rp].strip()
    if not inner or inner == 'void':
        return ''
    parts, cur, ad = [], [], 0
    for ch in inner:
        if ch == '<':
            ad += 1
        elif ch == '>':
            ad = max(0, ad - 1)
        elif ch == ',' and ad == 0:
            parts.append(''.join(cur).strip())
            cur = []
            continue
        cur.append(ch)
    if cur:
        parts.append(''.join(cur).strip())
    types = []
    for p in parts:
        p = p.split('=', 1)[0].strip()
        m = re.match(r'^(.+?)\s+[A-Za-z_\u0080-\uffff][0-9A-Za-z_\u0080-\uffff]*$', p)
        ty = m.group(1).strip() if m else p
        types.append(re.sub(r'\s+', ' ', ty))
    return ','.join(types)


def mangled_names(f):
    """JAF 名 A::B::C 在 AIN 里可能的名字（不带重载序号）。"""
    name = f['name']
    cands = [name]
    pos = [m.start() for m in re.finditer('::', name)]
    for p in reversed(pos):
        cands.append(name[:p] + '@' + name[p + 2:])
    if pos:
        q, last = name[:pos[-1]], name[pos[-1] + 2:]
        if last == q.split('::')[-1]:
            cands.append(q + '@0')
        if last == '~' + q.split('::')[-1]:
            cands.append(q + '@1')
    return cands


RT_WARN = {
    'diff': '注意：这个函数没有通过往返验证——把反编译出的源码原样编译回去，得到的代码与原版不一致。'
            '修改它之后请重点测试相关功能。',
    'fail': '注意：这个函数含有编译器暂不支持的写法，原样也无法编译：',
}


def rt_note(f):
    rt = f.get('rt')
    if not rt or rt == 'ok':
        return ''
    if rt == 'diff':
        return RT_WARN['diff']
    why = rt[6:].replace('unsupported: ', '')
    if why.startswith('error: type: '):
        why = '类型检查未通过——' + why[len('error: type: '):]
    elif why.startswith('error: '):
        why = why[len('error: '):]
    if why.startswith('exception'):
        why = '（编译器内部尚未处理的情况，多为 `(p = 类型(表达式))` 这类隐式声明的类型转换）'
    return RT_WARN['fail'] + why


def jam_names(f):
    """JAF 名 A::B::C 在 out.jam 里可能是 A::B@C、A@B::C 或原样。"""
    name = f['name']
    suffix = '#%d' % f['ord'] if f['ord'] else ''
    cands = [name + suffix]
    pos = [m.start() for m in re.finditer('::', name)]
    for p in reversed(pos):
        cands.append(name[:p] + '@' + name[p + 2:] + suffix)
    # 构造函数 S::S -> S@0，析构 S::~S -> S@1
    if pos:
        q, last = name[:pos[-1]], name[pos[-1] + 2:]
        if last == q.split('::')[-1]:
            cands.append(q + '@0' + suffix)
        if last == '~' + q.split('::')[-1]:
            cands.append(q + '@1')
    return cands


# ----------------------------------------------------------------- 补丁文件

def legacy_slug(f):
    s = re.sub(r'[^0-9A-Za-z_一-鿿぀-ヿ＀-￯]+', '_', f['name']).strip('_')
    if f['ord']:
        s += '__%d' % f['ord']
    return s[:120]


def slug(f):
    # Keep a readable prefix. Hash the full identity, before punctuation
    # removal, case folding or truncation. Never use the transient UI id.
    identity = '%s\0%s\0%d' % (f['name'], f['sig_key'], f['sig_ord'])
    # Leave space for backup/written-back-* on Windows with MAX_PATH.
    return '%s__id_%s' % (legacy_slug(f)[:36], hashlib.sha256(identity.encode()).hexdigest()[:24])


def patch_relpath(path):
    """将补丁绝对路径规范为相对 PATCHES 的 POSIX 风格路径（如 'foo.jaf' 或 'story/foo.jaf'）。"""
    rel = os.path.relpath(path, PATCHES).replace('\\', '/')
    return rel


def patch_abspath(rel):
    """将相对 PATCHES 的补丁路径转为安全绝对路径。"""
    norm = os.path.normpath(os.path.join(PATCHES, *str(rel).replace('\\', '/').split('/')))
    base = os.path.normpath(PATCHES)
    if norm != base and not norm.startswith(base + os.sep):
        raise ValueError('非法补丁路径：%s' % rel)
    return norm


def patch_display(rel):
    return 'patches\\' + str(rel).replace('/', '\\')


def patch_locations(f):
    """分区只决定新文件的位置。读取旧文件时同时查两个目录和两种命名。"""
    primary = os.path.join(STORY_PATCHES if f.get('zone')=='story' else PATCHES, slug(f)+'.jaf')
    found, conflicts = [], []
    for directory in (PATCHES, STORY_PATCHES):
        for stem in (slug(f), legacy_slug(f)):
            path = os.path.join(directory,stem+'.jaf')
            if not os.path.isfile(path):
                continue
            owner = patch_target(patch_relpath(path))
            if owner is f:
                found.append(path)
            elif owner is None or stem == slug(f):
                conflicts.append(path)
    if len(found)>1 or conflicts:
        files='、'.join(patch_display(patch_relpath(p)) for p in found+conflicts)
        return primary, '补丁文件归属冲突，请核对：'+files
    return (found[0] if found else primary), None


def patch_path(f):
    return patch_locations(f)[0]


HEADER = '// jaf-editor: '
# 第二行：保存时只改了注释的补丁（注释补丁）。构建时不编译；原函数变了就标为过期。
KIND_MARK = '// jaf-editor-kind: comments'
# 第二行：新函数补丁（2026-11-25 加）。文件名 new__<名字>.jaf，内容是工程里没有的函数/方法/全局变量，
# 构建时和普通补丁一样编译；在函数列表里排在反编译出的函数后面（id = 函数数 + 序号）。
NEW_MARK = '// jaf-editor-kind: new'
# 第二行（代码补丁保存时自动写入）：保存时对应原基底函数的代码指纹，用于检测外部 AIN/out.jam 更新冲突。
BASE_MARK = '// jaf-editor-base: '
NEW_PREFIX = 'new__'


def base_code_hash(f):
    return hashlib.sha256(code_key(INDEX.source(f)).encode('utf-8')).hexdigest()[:16]


def patch_meta(path):
    """返回 (kind_mark, base_hash)：kind_mark 为 'comment'|'new'|None，base_hash 为 16 位十六进制或 None。"""
    kind_mark, base_hash = None, None
    with open(path, encoding='utf-8') as fh:
        l1 = fh.readline().rstrip('\n')
        if not l1.startswith(HEADER):
            return None, None
        for _ in range(2):
            ln = fh.readline().rstrip('\n')
            if ln == KIND_MARK:
                kind_mark = 'comment'
            elif ln == NEW_MARK:
                kind_mark = 'new'
            elif ln.startswith(BASE_MARK):
                base_hash = ln[len(BASE_MARK):].strip()
            else:
                break
    return kind_mark, base_hash


def read_patch(path):
    text = open(path, encoding='utf-8').read()
    name = ''
    if text.startswith(HEADER):
        first, _, text = text.partition('\n')
        name = first[len(HEADER):].strip()
    for _ in range(2):
        if text.startswith(KIND_MARK + '\n'):
            text = text[len(KIND_MARK) + 1:]
        elif text.startswith(NEW_MARK + '\n'):
            text = text[len(NEW_MARK) + 1:]
        elif text.startswith(BASE_MARK):
            _, _, text = text.partition('\n')
        else:
            break
    return name, text


def patch_second_line(path):
    with open(path, encoding='utf-8') as fh:
        fh.readline()
        return fh.readline().rstrip('\n')


def patch_marked_comments(path):
    return patch_meta(path)[0] == 'comment'


def patch_marked_new(path):
    return patch_meta(path)[0] == 'new'


WORD = re.compile(r'[0-9A-Za-z_\u0080-\uffff]')


def code_key(text):
    """源码去掉注释、规范空白之后的样子。两段源码只差注释和缩进、换行时 code_key 相同。
    字符串和字符常量原样保留；空白只在括号、逗号、分号旁边去掉，其余地方保留一个空格。"""
    toks = []          # ('s', 文本) 常量 / ('w', ' ') 空白 / ('c', 字符)
    i, n = 0, len(text)
    while i < n:
        c = text[i]
        if c in '"\'':
            j = i + 1
            while j < n and text[j] != c and text[j] != '\n':
                j += 2 if text[j] == '\\' else 1
            toks.append(('s', text[i:j + 1]))
            i = j + 1
        elif text.startswith('//', i):
            j = text.find('\n', i)
            i = n if j < 0 else j
        elif text.startswith('/*', i):
            j = text.find('*/', i + 2)
            if j < 0:              # 没有结束的块注释：留着，让它和原文不同
                toks.append(('s', text[i:]))
                break
            toks.append(('w', ' '))
            i = j + 2
        elif c.isspace():
            toks.append(('w', ' '))
            i += 1
        else:
            toks.append(('c', c))
            i += 1
    # 一遍扫描（以前对每个空白都往后找下一个记号，几万行的函数会卡住几分钟）
    out = []
    pending = False
    for t, v in toks:
        if t == 'w':
            pending = bool(out)
            continue
        if pending and out[-1][-1] not in '(){}[];,' and v[0] not in '(){}[];,':
            out.append(' ')
        pending = False
        out.append(v)
    return ''.join(out)


def signature_matches(f, text):
    # Ignore braces in comments and string defaults as well.
    header = text[:2048]
    stripped = strip_code_noise(header)
    if '{' not in stripped and len(text) > len(header):
        stripped = strip_code_noise(text)
    sig = ' '.join(stripped.split('{', 1)[0].split())
    return func_name(sig) == f['name'] and sig_param_key(sig) == f['sig_key']


def patch_target(fn):
    """Resolve old filenames (root or story/ subdir) only when exact header and signature agree."""
    INDEX.load()
    if getattr(INDEX, '_pmap_of', None) is not INDEX.funcs:
        paths = {}
        for f in INDEX.funcs:
            for stem in (slug(f), legacy_slug(f)):
                paths.setdefault((stem + '.jaf').casefold(), []).append(f)
        INDEX._pmap = paths
        INDEX._pmap_of = INDEX.funcs
    base = os.path.basename(str(fn).replace('\\', '/'))
    choices = INDEX._pmap.get(base.casefold(), [])
    if not choices:
        return None
    try:
        path = patch_abspath(fn)
    except ValueError:
        return None
    if os.path.isfile(path):
        name, text = read_patch(path)
        if patch_marked_new(path):
            return None
        choices = [f for f in choices if (name == f['name'] or (not name and len(choices) == 1))
                   and signature_matches(f, text)]
    return choices[0] if len(choices) == 1 else None


def patch_kind(fn, text):
    """'comment'：保存时只改了注释（文件带 KIND_MARK），现在代码仍与原始源码相同；
    'stale'：保存时是注释补丁，但原函数后来变了；
    'conflict'：代码补丁记录了保存时的基底指纹（BASE_MARK），但原基底函数后来被外部流程改过；
    'code'：普通代码补丁；'new'：新函数/全局变量补丁（带 NEW_MARK）。"""
    path = patch_abspath(fn)
    kmark, bhash = patch_meta(path)
    if kmark == 'new':
        return 'new'
    f = patch_target(fn)
    if f is None:
        return 'conflict'
    try:
        st = os.stat(path)
        key = (fn, st.st_mtime_ns, st.st_size, id(INDEX.funcs))
    except OSError:
        key = None
    if key is not None and key in KIND_CACHE:
        return KIND_CACHE[key]
    if kmark == 'comment':
        kind = 'comment' if (f is not None and not f.get('stub')
                             and code_key(text) == code_key(INDEX.source(f))) else 'stale'
    elif bhash:
        kind = 'code' if (f is not None and not f.get('stub')
                          and base_code_hash(f) == bhash) else 'conflict'
    else:
        kind = 'code'
    if key is not None:
        if len(KIND_CACHE) > 500:
            KIND_CACHE.clear()
        KIND_CACHE[key] = kind
    return kind


KIND_CACHE = {}


def _iter_patch_relpaths():
    """扫描 patches 根目录与 patches/story 子目录中的 .jaf 文件，返回排序后的相对路径。"""
    rels = []
    if os.path.isdir(PATCHES):
        for fn in sorted(os.listdir(PATCHES)):
            if fn.endswith('.jaf') and os.path.isfile(os.path.join(PATCHES, fn)):
                rels.append(fn)
    if os.path.isdir(STORY_PATCHES):
        for fn in sorted(os.listdir(STORY_PATCHES)):
            if fn.endswith('.jaf') and os.path.isfile(os.path.join(STORY_PATCHES, fn)):
                rels.append('story/' + fn)
    return rels


def list_patches():
    res = []
    targets = {}
    for rel in _iter_patch_relpaths():
        full = patch_abspath(rel)
        name, text = read_patch(full)
        tf = patch_target(rel)
        kind = patch_kind(rel, text)
        if tf and tf['id'] in targets:
            targets[tf['id']]['kind'] = kind = 'conflict'
        pzone = (tf['zone'] if tf else
                 'story' if rel.startswith('story/') else
                 'mod' if kind == 'new' else 'engine')
        res.append(dict(
            file=rel,
            name=name or os.path.basename(rel)[:-4],
            text=text,
            kind=kind,
            zone=pzone,
            ord=(tf['ord'] if tf else 0),
            sig_ord=(tf.get('sig_ord', 0) if tf else 0),
        ))
        if tf:
            targets[tf['id']] = res[-1]
    return res


BUILT_KINDS = ('code', 'new')     # 构建时编译的补丁


def new_entries(patches=None):
    """新函数补丁，按文件名排序；id 接在反编译出的函数后面。"""
    INDEX.load()
    base = len(INDEX.funcs)
    res = []
    for p in (patches if patches is not None else list_patches()):
        if p['kind'] == 'new':
            res.append(dict(p, id=base + len(res)))
    return res


def find_new(fid):
    INDEX.load()
    k = int(fid) - len(INDEX.funcs)
    ents = new_entries()
    return ents[k] if 0 <= k < len(ents) else None


def find_new_req(body):
    """请求里的新函数补丁：优先按文件名找（别的新函数补丁增删后 id 会变），没有文件名再按 id。"""
    fn = body.get('file')
    if fn:
        return next((e for e in new_entries() if e['file'] == fn), None)
    fid = body.get('id')
    return find_new(fid) if fid is not None else None


def strip_code_noise(text):
    """去掉注释和字符串/字符常量（换成空格），行数不变。"""
    out = []
    i, n = 0, len(text)
    while i < n:
        c = text[i]
        if text.startswith('//', i):
            j = text.find('\n', i)
            i = n if j < 0 else j
        elif text.startswith('/*', i):
            j = text.find('*/', i + 2)
            j = n if j < 0 else j + 2
            out.append(re.sub(r'[^\n]', ' ', text[i:j]))
            i = j
        elif c in '"\'':
            j = i + 1
            while j < n and text[j] != c and text[j] != '\n':
                j += 2 if text[j] == '\\' and j + 1 < n and text[j + 1] != '\n' else 1
            end = min(j + 1 if j < n and text[j] == c else j, n)
            out.append(' ' * (end - i))
            i = end
        else:
            out.append(c)
            i += 1
    return ''.join(out)


_ID_CH = r'0-9A-Za-z_\u0080-\uffff'


def _split_top_level(text, sep):
    """按顶层分隔符 sep 切分，忽略 () [] {} <> 内部。"""
    out, cur = [], []
    dp = db = dc = da = 0
    for ch in text:
        if ch == '(':
            dp += 1
        elif ch == ')':
            dp = max(0, dp - 1)
        elif ch == '[':
            db += 1
        elif ch == ']':
            db = max(0, db - 1)
        elif ch == '{':
            dc += 1
        elif ch == '}':
            dc = max(0, dc - 1)
        elif ch == '<':
            da += 1
        elif ch == '>':
            da = max(0, da - 1)
        elif ch == sep and dp == db == dc == da == 0:
            out.append(''.join(cur))
            cur = []
            continue
        cur.append(ch)
    if cur:
        out.append(''.join(cur))
    return out


def _extract_var_names_from_stmt(stmt):
    """从顶层变量/常量声明语句中提取 (is_const, [name, ...])。"""
    s = stmt.strip().rstrip(';').strip()
    if not s:
        return False, []
    is_const = False
    if re.match(r'^const\b', s):
        is_const = True
        s = re.sub(r'^const\s+', '', s).strip()
    # 去掉前导类型修饰符与类型名（支持 ref、array@T、option<T>、A::B）
    m_ty = re.match(
        r'^(?:(?:ref|const)\s+)*(?:array@)?(?:option<[^>]+>|[' + _ID_CH + r':<>]+(?:\s*<[^>]+>)?)\s+(.+)$',
        s, re.S,
    )
    if not m_ty:
        return is_const, []
    rest = m_ty.group(1).strip()
    names = []
    for part in _split_top_level(rest, ','):
        part = part.strip()
        if not part:
            continue
        lhs = _split_top_level(part, '=')[0].strip()
        m_id = re.match(r'^([' + _ID_CH + r']+)', lhs)
        if m_id:
            names.append(m_id.group(1))
    return is_const, names


def _analyze_struct_body(cls_name, is_interface, has_implements, body):
    """分析 class/struct 体内是否仅声明方法（用于保护已有游戏类成员变量不被误改）。"""
    short_cls = cls_name.rsplit('::', 1)[-1]
    has_member_var = False
    has_ctor_or_dtor = False
    has_inline_body = False
    methods = []  # [(Class::Method, sig_key)]

    i, n = 0, len(body)
    cur = []
    depth = 0
    while i < n:
        ch = body[i]
        if ch == '{':
            has_inline_body = True
            head = ''.join(cur).strip()
            cur = []
            # 跳过内联函数体直到匹配 }
            depth = 1
            i += 1
            while i < n and depth > 0:
                if body[i] == '{':
                    depth += 1
                elif body[i] == '}':
                    depth -= 1
                i += 1
            if head:
                head = re.sub(r'^(?:public|private)\s*:\s*', '', head).strip()
                if '(' in head:
                    fn = func_name(head)
                    if fn in (short_cls, '~' + short_cls):
                        has_ctor_or_dtor = True
                    elif fn:
                        methods.append((cls_name + '::' + fn, sig_param_key(head)))
            continue
        if ch == ';':
            stmt = ''.join(cur).strip()
            cur = []
            i += 1
            # 去掉可能紧跟的前导访问控制标签
            while True:
                m_acc = re.match(r'^(?:public|private)\s*:\s*(.*)$', stmt, re.S)
                if not m_acc:
                    break
                stmt = m_acc.group(1).strip()
            if not stmt or re.match(r'^const\b', stmt):
                continue
            if '(' in stmt and not re.match(r'^delegate\b', stmt):
                fn = func_name(stmt)
                if fn in (short_cls, '~' + short_cls):
                    has_ctor_or_dtor = True
                elif fn:
                    methods.append((cls_name + '::' + fn, sig_param_key(stmt)))
            else:
                has_member_var = True
            continue
        cur.append(ch)
        i += 1
    adds_methods_only = (
        (not is_interface) and (not has_implements)
        and (not has_member_var) and (not has_ctor_or_dtor) and (not has_inline_body)
    )
    return dict(
        name=cls_name,
        is_interface=is_interface,
        has_implements=has_implements,
        has_member_var=has_member_var,
        has_ctor_or_dtor=has_ctor_or_dtor,
        has_inline_body=has_inline_body,
        adds_methods_only=adds_methods_only,
        methods=methods,
    )


def extract_new_decls(src):
    """解析新补丁源码里的全部顶层声明：函数/重载、结构体/类、枚举、委托、functype、全局变量、常量。"""
    clean = strip_code_noise(src)
    decls = dict(
        functions=[],      # [(name, sig_key)]
        structs=[],        # [dict(name, is_interface, adds_methods_only, methods, ...)]
        enums=[],          # [name]
        anon_enums=0,
        delegates=[],      # [name]
        functypes=[],      # [name]
        globals=[],        # [name]
        consts=[],         # [name]
        global_groups=[],  # [name]
    )
    i, n = 0, len(clean)
    buf = []
    while i < n:
        ch = clean[i]
        if ch == '{':
            header = ''.join(buf).strip()
            buf = []
            # 找到配对的 }
            depth = 1
            j = i + 1
            while j < n and depth > 0:
                if clean[j] == '{':
                    depth += 1
                elif clean[j] == '}':
                    depth -= 1
                j += 1
            body = clean[i + 1:j - 1]
            i = j
            # 跳过紧跟的 ;（struct/class/enum 尾部）
            while i < n and clean[i].isspace():
                i += 1
            if i < n and clean[i] == ';':
                i += 1
            if not header:
                continue
            m_st = re.match(r'^(class|struct|interface)\s+([' + _ID_CH + r':]+)\s*(.*)$', header, re.S)
            if m_st:
                kind_kw, sname, tail = m_st.group(1), m_st.group(2), m_st.group(3).strip()
                has_impl = bool(tail)
                decls['structs'].append(_analyze_struct_body(sname, kind_kw == 'interface', has_impl, body))
                continue
            m_en = re.match(r'^enum(?:\s+([' + _ID_CH + r':]+))?\s*$', header)
            if m_en:
                if m_en.group(1):
                    decls['enums'].append(m_en.group(1))
                else:
                    decls['anon_enums'] += 1
                continue
            m_gg = re.match(r'^globalgroup\s+([' + _ID_CH + r']+)$', header)
            if m_gg:
                decls['global_groups'].append(m_gg.group(1))
                for sub in _split_top_level(body, ';'):
                    ic, vnames = _extract_var_names_from_stmt(sub)
                    (decls['consts'] if ic else decls['globals']).extend(vnames)
                continue
            if '(' in header:
                fn = func_name(header)
                if fn:
                    decls['functions'].append((fn, sig_param_key(header)))
            continue
        if ch == ';':
            stmt = ''.join(buf).strip()
            buf = []
            i += 1
            if not stmt:
                continue
            m_dg = re.match(r'^(delegate|functype)\s+.+?\b([' + _ID_CH + r':]+)\s*\(', stmt, re.S)
            if m_dg:
                (decls['delegates'] if m_dg.group(1) == 'delegate' else decls['functypes']).append(m_dg.group(2))
                continue
            if re.match(r'^(class|struct|interface|enum|globalgroup)\b', stmt):
                continue
            # 忽略带括号但无 '=' 的纯前向函数声明（例如 void Foo(int x);）
            if '(' in stmt and '=' not in stmt:
                continue
            ic, vnames = _extract_var_names_from_stmt(stmt)
            (decls['consts'] if ic else decls['globals']).extend(vnames)
            continue
        buf.append(ch)
        i += 1
    return decls


def defined_functions(src):
    """源码里顶层定义的函数名（按出现顺序去重）。"""
    out = []
    for fn, _ in extract_new_decls(src)['functions']:
        if fn not in out:
            out.append(fn)
    return out


def _new_decl_summary(decls):
    parts = []
    if decls['functions']:
        parts.append('%d 个函数' % len(decls['functions']))
    new_st = [s['name'] for s in decls['structs'] if not s['adds_methods_only']]
    ext_st = [s['name'] for s in decls['structs'] if s['adds_methods_only']]
    if new_st:
        parts.append('%d 个结构体/类（%s）' % (len(new_st), '、'.join(new_st[:4])))
    if ext_st:
        parts.append('扩展已有类 %s' % '、'.join(ext_st[:4]))
    if decls['enums']:
        parts.append('%d 个枚举（%s）' % (len(decls['enums']), '、'.join(decls['enums'][:4])))
    if decls['delegates']:
        parts.append('%d 个委托（%s）' % (len(decls['delegates']), '、'.join(decls['delegates'][:4])))
    if decls['globals']:
        parts.append('%d 个全局变量' % len(decls['globals']))
    if decls['consts']:
        parts.append('%d 个常量' % len(decls['consts']))
    return '、'.join(parts) or '声明补丁'


def _source_order_tier(src):
    """补丁编译排序权重：0=含新建 struct/class/enum/delegate；1=含全局/常量/已有类扩展；2=纯函数/方法。"""
    d = extract_new_decls(src)
    has_new_types = any(not s['adds_methods_only'] for s in d['structs']) or bool(d['enums'] or d['delegates'])
    if has_new_types:
        return 0
    if d['structs'] or d['globals'] or d['consts']:
        return 1
    return 2


def _order_patch_sources(sources):
    """将含新建类型声明的补丁排在最前，确保跨补丁引用与类外方法按序注册。"""
    return sorted(sources, key=lambda item: _source_order_tier(item[1]))


def check_new_source(src, own_file=None):
    """新补丁预检：支持新函数、已有函数新参数重载、新建 struct/class/enum/delegate、纯全局/常量补丁及跨补丁查重。
    返回 (主标识名列表, 错误文字或 '')。"""
    d = extract_new_decls(src)
    primary_names = []
    for fn, _ in d['functions']:
        if fn not in primary_names:
            primary_names.append(fn)
    if not primary_names:
        for nm in ([s['name'] for s in d['structs'] if not s['adds_methods_only']]
                   + d['enums'] + d['delegates'] + d['globals'] + d['consts']
                   + [s['name'] for s in d['structs']]):
            if nm not in primary_names:
                primary_names.append(nm)
    errs = []
    if d['anon_enums']:
        errs.append('AIN v12 要求命名枚举，不支持匿名 enum { ... };，请写 enum RMyEnum { A = 0, B = 1 };。')
    for ft in d['functypes']:
        errs.append('「%s」：AIN v12 不支持 functype，请改用 delegate 声明委托类型。' % ft)
    if not primary_names:
        if errs:
            return [], '\n'.join(errs)
        return [], (
            '没有找到有效的函数、类型（struct/class/enum/delegate）或全局/常量声明。示例：\n'
            'struct RMyState { int phase = 1; array@int orbs[6]; };\n'
            'int RMyFunc(int x) { return x; }'
        )

    INDEX.load()
    sym = ensure_symbols()
    base_sigs = getattr(INDEX, 'sig_set', set())

    # 结构体/类：放开新建 struct/class 与已有类纯方法扩展，严禁修改已有游戏类成员变量/构造/析构（保护旧存档！）
    seen_st = set()
    for s in d['structs']:
        sn = s['name']
        if s['is_interface']:
            errs.append('「%s」：暂不支持新建 interface，请改用 struct 或 class。' % sn)
            continue
        if sn in seen_st:
            errs.append('「%s」在当前补丁中重复定义了。' % sn)
        seen_st.add(sn)
        if sn in sym._base_classes:
            if not s['adds_methods_only']:
                errs.append(
                    '「%s」是游戏已有类/结构体：为保护既有存档反序列化布局，禁止修改其成员变量、构造或析构函数；'
                    '请使用全新名称新建 struct/class，或仅在 class 中声明要追加的新方法并在类外定义。' % sn
                )

    # 枚举 / 委托 / 全局变量与基底查重 + 文件内查重
    for label, key, base_tbl in [
        ('枚举', 'enums', sym._base_enums),
        ('委托', 'delegates', sym._base_delegates),
        ('全局变量', 'globals', sym._base_globals),
    ]:
        seen = set()
        for nm in d[key]:
            if nm in seen:
                errs.append('%s「%s」在当前补丁中重复声明了。' % (label, nm))
            seen.add(nm)
            if nm in base_tbl:
                errs.append('%s「%s」在工程基底中已存在，不可重复定义。' % (label, nm))

    # 函数：按 (函数名, 参数类型列表) 查重，放行合法的新参数重载！
    seen_fn_sig = set()
    for fn, pkey in d['functions']:
        sig_disp = '%s(%s)' % (fn, pkey)
        if (fn, pkey) in seen_fn_sig:
            errs.append('函数「%s」在当前补丁中重复定义了。' % sig_disp)
        seen_fn_sig.add((fn, pkey))
        if (fn, pkey) in base_sigs:
            errs.append(
                '「%s」是工程里已有的同名同参函数：请在左侧打开它直接修改；'
                '若要给已有函数添加新重载，请使用不同的参数类型列表。' % sig_disp
            )

    # 跨补丁查重（对比其他 new__*.jaf）
    for e in new_entries():
        if e['file'] == own_file:
            continue
        od = extract_new_decls(e['text'])
        dup_fn = seen_fn_sig & set(od['functions'])
        for fn, pkey in sorted(dup_fn):
            errs.append('函数「%s(%s)」已经在另一个新补丁 patches\\%s 里定义了。' % (fn, pkey, e['file']))
        own_new_st = {s['name'] for s in d['structs'] if not s['adds_methods_only']}
        oth_new_st = {s['name'] for s in od['structs'] if not s['adds_methods_only']}
        for sn in sorted(own_new_st & oth_new_st):
            errs.append('结构体/类「%s」已经在另一个新补丁 patches\\%s 里定义了。' % (sn, e['file']))
        for label, key in [('枚举', 'enums'), ('委托', 'delegates'), ('全局变量', 'globals'), ('常量', 'consts')]:
            for nm in sorted(set(d[key]) & set(od[key])):
                errs.append('%s「%s」已经在另一个新补丁 patches\\%s 里定义了。' % (label, nm, e['file']))

    return primary_names, '\n'.join(errs)


def new_file_name(name, zone=None):
    base = NEW_PREFIX + re.sub(r'[^0-9A-Za-z_一-鿿぀-ヿ＀-￯]+', '_', name).strip('_')[:100]
    prefix = 'story/' if zone == 'story' else ''
    fn, k = prefix + base + '.jaf', 2
    while os.path.exists(patch_abspath(fn)):
        fn, k = '%s%s_%d.jaf' % (prefix, base, k), k + 1
    return fn


COMMENT_NOTE = '只改了注释：构建和部署时不会重新编译这个函数，游戏里的代码保持原样。'
STALE_NOTE = ('这个注释补丁已过期：原函数的代码后来变了（常规 out.jam 流程改过它），'
              '补丁里的代码已经不是现在的版本。构建时不会应用它；请对照原始源码重新加注释，或者「还原」。')
CONFLICT_NOTE = ('基底冲突：保存这个代码补丁后，原基底函数已被外部流程（如 out.jam）修改。'
                 '为避免静默覆盖新版本，构建已自动拦截！请打开右侧「对比基底」合并最新改动后重新「确认并保存」，或点「还原」。')


def patch_digest(patches):
    h = hashlib.sha256()
    for p in sorted(patches, key=lambda p: p['file']):
        h.update(json.dumps([p['file'], p['name'], p['kind'], p['sig_ord'], p['text']],
                            ensure_ascii=False).encode('utf-8') + b'\0')
    return h.hexdigest()


def find_func(name, ordinal=0):
    INDEX.load()
    for f in INDEX.funcs:
        if f['name'] == name and f['ord'] == ordinal:
            return f
    return None


# ----------------------------------------------------------------- 编译

def run_patch(sources, out_path, *, base_sj=None, pje=None, isolated=False):
    """sources: [(显示名, 源码文本)] 或 [(显示名, 源码文本, sig_ord)]。返回 (ok, 输出文本)。"""
    st = load_state()
    fwd = load_map()
    problem = project_problem(st)
    if problem:
        return False, problem
    # 每次编译使用私有目录。探针即使缺少缓存也只在自己的目录生成临时基底。
    with tempfile.TemporaryDirectory(prefix='jaf_', dir=os.path.dirname(os.path.abspath(out_path))) as pdir:
        if base_sj is None:
            if isolated and (st.get('base_sj_of') != st['clean_sha'] or not os.path.isfile(BASE_SJ)):
                base_sj = os.path.join(pdir, 'base.sj.ain')
                remap_ain(CLEAN, base_sj, fwd)
            else:
                if not isolated:
                    ensure_base_sj(st, fwd)
                base_sj = BASE_SJ
        cmd = [SYS4C, 'patch', pje or PJE, '--keep-crc', '--base-ain', base_sj, '-o', out_path]
        return _compile_patch(sources, out_path, fwd, pdir, cmd)


def _compile_patch(sources, out_path, fwd, pdir, cmd):
    names = {}
    for k, item in enumerate(sources):
        if len(item) == 3:
            name, text, sig_ord = item
        else:
            name, text = item
            sig_ord = 0
        fn = os.path.join(pdir, 'p%03d.jaf' % k)
        open(fn, 'w', encoding='utf-8', newline='\n').write(to_sj(text.replace('\r\n', '\n'), fwd))
        names[os.path.basename(fn)] = name
        cmd += ['--source', fn]
        if sig_ord and sig_ord > 0:
            cmd += ['--source-ordinal', '%s=%d' % (fn, sig_ord)]
    if os.path.exists(out_path):
        os.remove(out_path)
    code, out = run(cmd, cwd=pdir)
    out = from_sj(out, fwd)
    # 把临时文件路径换成函数名
    def repl(m):
        return '【%s】' % names.get(m.group(1), m.group(1))
    out = re.sub(r'(?:[A-Za-z]:)?[^\s:]*[\\/](p\d{3}\.jaf)', repl, out)
    out = out.replace('\r\n', '\n')
    out = out.replace('The AIN v11+ code generator does not support this yet:', '代码生成器暂不支持这种写法：')
    out = re.sub(r'\x1b\[[0-9;]*m', '', out)
    ok = code == 0 and os.path.exists(out_path)
    return ok, out.strip()


def is_new_request(body):
    INDEX.load()
    fid = body.get('id')
    return bool(body.get('new')) or (fid is not None and int(fid) >= len(INDEX.funcs))


def api_check(body):
    if problem := project_problem(load_state(), body):
        return dict(ok=False, output=problem)
    INDEX.load()
    src = body['source']
    fid = body.get('id')
    if is_new_request(body):
        f = None
        ent = find_new_req(body)
        own = ent['file'] if ent else None
        names, err = check_new_source(src, own)
        if err:
            return dict(ok=False, output=err)
        name = names[0]
    else:
        f = INDEX.funcs[int(fid)] if fid is not None else None
        name = f['name'] if f else body.get('name', '新函数')
        own = patch_relpath(patch_path(f)) if f else None
        # 已有普通补丁（没有注释补丁标记）的函数照常编译：它部署的就是重编译后的版本
        has_code_patch = bool(f) and os.path.exists(patch_path(f)) and not patch_marked_comments(patch_path(f))
        if f and not f.get('stub') and not has_code_patch and code_key(src) == code_key(INDEX.source(f)):
            return dict(ok=True, comments_only=True,
                        output='代码与原始源码相同，只有注释变化，不需要编译。\n' + COMMENT_NOTE)
    all_patches = list_patches()
    if any(p['kind'] == 'conflict' for p in all_patches):
        return dict(ok=False, output='有补丁存在基底或文件归属冲突，请先核对后保存。')
    # 预检 GBK 可编码性，避免检查通过但构建时回转 GBK 报错
    bad_gbk = sorted({ch for ch in src if ord(ch) > 0x7F and not _gbk_ok(ch)})
    if bad_gbk:
        return dict(ok=False, output='源码包含无法用 GBK 编码的字符（构建回写 AIN 会失败）：' + ''.join(bad_gbk[:30]))
    # 新函数补丁总是一起编译：被检查的代码可能调用里面的函数
    news = [(p['name'], p['text'], 0) for p in all_patches if p['kind'] == 'new' and p['file'] != own]
    others = [(p['name'], p['text'], p.get('sig_ord', 0)) for p in all_patches if p['kind'] == 'code' and p['file'] != own]
    with_others = bool(body.get('with_patches'))
    cur_sig_ord = f.get('sig_ord', 0) if f else 0
    sources = _order_patch_sources(news + (others if with_others else []) + [(name, src, cur_sig_ord)])
    ok, out = run_patch(sources, os.path.join(WORK, 'check.sj.ain'))
    diags = [] if ok else parse_diagnostics(out)
    out = out or ('编译通过' if ok else '编译失败（没有输出）')
    if ok and f and f.get('rt') == 'diff':
        out += '\n' + RT_WARN['diff']
    return dict(ok=ok, output=out, diagnostics=diags)


def api_check_all(body):
    """一键联动检查全部（或指定分区）代码补丁与新函数补丁（可选带入编辑器中尚未保存的当前缓冲）。"""
    if problem := project_problem(load_state(), body):
        return dict(ok=False, output=problem, diagnostics=[])
    INDEX.load()
    zone_filter = (body.get('zone') or '').strip()
    if zone_filter and zone_filter not in workspace_zones.ZONE_BY_ID:
        return dict(ok=False, output='未知的工程分区：%s' % zone_filter, diagnostics=[])
    all_patches = list_patches()
    relevant_for_conflict = [p for p in all_patches if not zone_filter or p.get('zone') == zone_filter]
    conflicts = [p['name'] for p in relevant_for_conflict if p['kind'] == 'conflict']
    if conflicts:
        return dict(ok=False, diagnostics=[], output=(
            '存在 %d 个基底冲突补丁，请先合并冲突后再检查：\n  - %s'
        ) % (len(conflicts), '\n  - '.join(conflicts)))
    patches = [p for p in all_patches if p['kind'] in BUILT_KINDS
               and (not zone_filter or p.get('zone') == zone_filter)]
    # 若前端传入当前未保存内容，将其替换/加入本次联动检查
    cur_src = body.get('source')
    cur_id = body.get('id')
    if cur_src is not None and cur_id is not None:
        if is_new_request(body):
            ent = find_new_req(body)
            own = ent['file'] if ent else None
            cur_zone = (ent.get('zone') if ent else None) or (body.get('new_zone') or 'mod')
            if not zone_filter or cur_zone == zone_filter:
                names, err = check_new_source(cur_src, own)
                if err:
                    return dict(ok=False, diagnostics=[], output=err)
                patches = [p for p in patches if p['file'] != own]
                patches.append(dict(name=names[0], text=cur_src, sig_ord=0, kind='new', file=own or '', zone=cur_zone))
        else:
            f = INDEX.funcs[int(cur_id)]
            if not zone_filter or f.get('zone') == zone_filter:
                own = patch_relpath(patch_path(f))
                has_code = os.path.exists(patch_path(f)) and not patch_marked_comments(patch_path(f))
                if has_code or code_key(cur_src) != code_key(INDEX.source(f)):
                    patches = [p for p in patches if p['file'] != own]
                    patches.append(dict(name=f['name'], text=cur_src, sig_ord=f.get('sig_ord', 0), kind='code',
                                        file=own, zone=f.get('zone')))
    if not patches:
        if zone_filter:
            z = workspace_zones.ZONE_BY_ID[zone_filter]
            return dict(ok=True, diagnostics=[], output='【%s %s】分区当前没有需要编译的代码补丁或新函数补丁。' % (z['icon'], z['label']))
        return dict(ok=True, diagnostics=[], output='当前没有需要联动编译的代码补丁或新函数补丁。')
    for p in patches:
        bad_gbk = sorted({ch for ch in p['text'] if ord(ch) > 0x7F and not _gbk_ok(ch)})
        if bad_gbk:
            return dict(ok=False, diagnostics=[], output='【%s】包含无法用 GBK 编码的字符：%s' % (p['name'], ''.join(bad_gbk[:30])))
    ok, out = run_patch(_order_patch_sources([(p['name'], p['text'], p.get('sig_ord', 0)) for p in patches]),
                        os.path.join(WORK, 'check_all.sj.ain'))
    diags = [] if ok else parse_diagnostics(out)
    if ok:
        if zone_filter:
            z = workspace_zones.ZONE_BY_ID[zone_filter]
            msg = '【%s %s】分区 %d 个补丁独立编译通过：%s' % (
                z['icon'], z['label'], len(patches), '、'.join(p['name'] for p in patches))
        else:
            msg = '全部 %d 个补丁联动编译通过：%s' % (len(patches), '、'.join(p['name'] for p in patches))
        if out:
            msg += '\n' + out
        return dict(ok=True, output=msg, diagnostics=[])
    return dict(ok=False, output=out or '联动检查失败（没有输出）', diagnostics=diags)


def _gbk_ok(ch):
    try:
        ch.encode('gbk')
        return True
    except UnicodeEncodeError:
        return False


def api_build(body):
    if READ_ONLY:
        return dict(ok=False, output=READ_ONLY_MSG)
    st = load_state()
    forget_build(st)
    save_state(st)
    if problem := project_problem(st, body):
        return dict(ok=False, output=problem)
    base_sha, root_sha = st['clean_sha'], st['root_sha']
    jam_sha = sha256(OUT_JAM) if os.path.isfile(OUT_JAM) else None
    all_patches = list_patches()
    conflicts = [p['name'] for p in all_patches if p['kind'] == 'conflict']
    if conflicts:
        return dict(ok=False, output=(
            '构建已拦截：%d 个代码补丁对应的基底函数已被外部流程修改，继续构建会覆盖最新改动：\n  - %s\n'
            '请先打开对应函数查看右侧「对比基底」合并改动并重新保存，或还原后再构建。'
        ) % (len(conflicts), '\n  - '.join(conflicts)))
    patches = [p for p in all_patches if p['kind'] in BUILT_KINDS]
    comment = [p['name'] for p in all_patches if p['kind'] == 'comment']
    stale = [p['name'] for p in all_patches if p['kind'] == 'stale']
    notes = ''
    if comment:
        notes += '\n%d 个注释补丁没有编译（只加了注释，代码保持原样）：%s' % (len(comment), '、'.join(comment))
    if stale:
        notes += '\n%d 个注释补丁已过期，没有应用（原函数后来变了，请打开核对）：%s' % (len(stale), '、'.join(stale))
    out_sj = os.path.join(WORK, 'out.sj.ain')
    out_gbk = os.path.join(BUILD, 'Rance10.ain')
    if os.path.exists(out_gbk):
        os.remove(out_gbk)
    if not patches:
        shutil.copyfile(CLEAN, out_gbk)
        msg = '没有需要编译的补丁，构建结果就是干净基底。'
    else:
        ok, out = run_patch(_order_patch_sources([(p['name'], p['text'], p.get('sig_ord', 0)) for p in patches]), out_sj)
        if not ok:
            return dict(ok=False, output=out, diagnostics=parse_diagnostics(out))
        back_ain(out_sj, out_gbk, load_map())
        a = ainstr.load(CLEAN)
        b = ainstr.load(out_gbk)
        ca = struct.unpack_from('<i', a, 12)[0]
        cb = struct.unpack_from('<i', b, 12)[0]
        same = a[16:16 + ca] == b[16:16 + ca]
        n_story = sum(1 for p in patches if p.get('zone') == 'story')
        zone_note = ('（含核心 %d 个、剧情 %d 个，已自动合并）' % (len(patches) - n_story, n_story)) if n_story else ''
        msg = '%s\n应用了 %d 个补丁%s：%s\n代码段 %d → %d 字节（+%d），原有代码%s。' % (
            out + '\n' if out else '', len(patches), zone_note, '、'.join(p['name'] for p in patches),
            ca, cb, cb - ca, '未改动' if same else '发生了变化（异常，请不要部署）')
        if not same:
            if os.path.exists(out_gbk):
                os.remove(out_gbk)
            return dict(ok=False, output=msg)
        gate_ok, gate_rep, _ = aincheck.check_patched_ain(CLEAN, out_gbk)
        msg += '\n' + gate_rep
        if not gate_ok:
            if os.path.exists(out_gbk):
                os.remove(out_gbk)
            st = load_state()
            st.pop('build_sha', None)
            st.pop('build_digest', None)
            save_state(st)
            return dict(ok=False, output=msg.strip())
    st = load_state()
    if (project_problem(st) or st['clean_sha'] != base_sha or st['root_sha'] != root_sha
            or jam_sha != (sha256(OUT_JAM) if os.path.isfile(OUT_JAM) else None)
            or patch_digest(all_patches) != patch_digest(list_patches())):
        return dict(ok=False, output='构建期间工程、游戏文件或补丁发生变化，产物已失效。')
    st['build_clean_sha'] = base_sha
    st['build_root_sha'] = root_sha
    st['build_jam_sha'] = jam_sha
    st['build_sha'] = sha256(out_gbk)
    st['build_time'] = time.strftime('%Y-%m-%d %H:%M:%S')
    st['build_patches'] = [p['name'] for p in patches]
    st['build_digest'] = patch_digest(all_patches)
    save_state(st)
    return dict(ok=True, output=msg.strip() + notes + '\n构建产物：build\\Rance10.ain（尚未部署）')


def api_deploy(body):
    if READ_ONLY:
        return dict(ok=False, output=READ_ONLY_MSG)
    st = load_state()
    if problem := project_problem(st, body):
        return dict(ok=False, output=problem)
    if (st.get('build_root_sha') != st['root_sha'] or st.get('build_clean_sha') != st['clean_sha']
            or st.get('build_jam_sha') != (sha256(OUT_JAM) if os.path.isfile(OUT_JAM) else None)):
        return dict(ok=False, output='构建与当前 AIN 或 out.jam 不匹配，请先确认基底并重新构建。')
    out_gbk = os.path.join(BUILD, 'Rance10.ain')
    if not os.path.exists(out_gbk) or sha256(out_gbk) != st.get('build_sha'):
        return dict(ok=False, output='请先构建。')
    patches = list_patches()
    if any(p['kind'] == 'conflict' for p in patches) or st.get('build_digest') != patch_digest(patches):
        return dict(ok=False, output='构建之后补丁有改动，请重新构建。')
    if game_running():
        return dict(ok=False, output='游戏正在运行，请先关闭游戏再部署。')
    root_sha = sha256(GAME_AIN)
    if root_sha != st['build_root_sha']:
        return dict(ok=False, output='根目录的 Rance10.ain 在构建之后被其他流程改过，请重新构建。')
    ts = time.strftime('%Y%m%d-%H%M%S')
    bak = os.path.join(BACKUP, 'Rance10.%s.ain' % ts)
    shutil.copyfile(GAME_AIN, bak)
    tmp_dst = GAME_AIN + '.jaf_editor_tmp'
    shutil.copyfile(out_gbk, tmp_dst)
    if (sha256(tmp_dst) != st['build_sha'] or sha256(bak) != root_sha
            or sha256(CLEAN) != st['build_clean_sha'] or sha256(GAME_AIN) != root_sha):
        os.remove(tmp_dst)
        return dict(ok=False, output='部署期间文件变化，已中止替换。')
    os.replace(tmp_dst, GAME_AIN)
    st['deployed_sha'] = sha256(GAME_AIN)
    st['root_sha'] = st['deployed_sha']
    st['deployed_time'] = time.strftime('%Y-%m-%d %H:%M:%S')
    st['deployed_patches'] = st.get('build_patches', [])
    st['deployed_digest'] = st.get('build_digest')
    st['deployed_hashes'] = {p['file']: hashlib.sha256(p['text'].encode('utf-8')).hexdigest()
                             for p in list_patches() if p['kind'] in BUILT_KINDS}
    save_state(st)
    baks = sorted(f for f in os.listdir(BACKUP) if f.endswith('.ain'))
    for old in baks[:-10]:
        os.remove(os.path.join(BACKUP, old))
    return dict(ok=True, output='已部署到游戏目录。\n部署前的文件备份在 backup\\%s\nSHA256 %s' % (
        os.path.basename(bak), st['deployed_sha']))


def current_func_code_hash(f, patch_text=None):
    """计算函数当前生效代码（若有活动代码补丁则取补丁，否则取基底源码）的规范代码指纹。"""
    pp, conflict = patch_locations(f)
    if conflict or (os.path.isfile(pp) and patch_kind(patch_relpath(pp),read_patch(pp)[1]) == 'conflict'):
        return 'conflict' 
    if patch_text is not None:
        txt = patch_text
    else:
        if os.path.isfile(pp) and not patch_marked_comments(pp) and patch_target(patch_relpath(pp)) is f:
            txt = read_patch(pp)[1]
        else:
            txt = INDEX.source(f)
    return hashlib.sha256(code_key(txt).encode('utf-8')).hexdigest()[:16]


_JAF_CALL_KEYWORDS = frozenset({
    'if', 'else', 'for', 'while', 'do', 'switch', 'case', 'default', 'return',
    'break', 'continue', 'goto', 'sizeof', 'new', 'assert', 'ref', 'const',
    'int', 'float', 'string', 'bool', 'lint', 'void', 'array', 'struct', 'class',
    'enum', 'delegate', 'functype', 'true', 'false', 'NULL', 'this', 'super',
})
_JAF_STRIP_RE = re.compile(r'//[^\n]*|/\*[\s\S]*?\*/|"(?:\\.|[^"\\])*"|\'(?:\\.|[^\'\\])*\'')
_JAF_QUAL_CALL_RE = re.compile(r'([A-Za-z_\u0080-\uffff]\w*(?:::[A-Za-z_\u0080-\uffff]\w*)+)\s*\(')
_JAF_BARE_CALL_RE = re.compile(r'(?<![A-Za-z0-9_\u0080-\uffff.:])([A-Za-z_\u0080-\uffff]\w*)\s*\(')
_JAF_THIS_MEM_RE = re.compile(r'\bthis\.([A-Za-z_\u0080-\uffff]\w*)\b')


def _strip_jaf_comments_and_strings(txt):
    return _JAF_STRIP_RE.sub(' ', txt)


def _bytecode_calls(f, body):
    """从当前 v12 基底取静态调用。方法号在参数前的 PUSH 中，不能把参数个数当作 FUNC。"""
    fno = f.get('func_no')
    if fno is None or not os.path.isfile(CLEAN):
        return set()
    sig = sha256_cached(CLEAN)
    if getattr(INDEX, '_code_sig', None) != sig:
        raw = ainstr.load(CLEAN)
        sec = aincheck._parse_sections(raw)
        start = sec['code_start']
        INDEX._code_info = (memoryview(raw)[start:start+sec['code_len']],
                            {n:addr for n,addr,_ in sec['funcs']},sec['vers'])
        INDEX._code_sig = sig
    code, addresses, version = INDEX._code_info
    pc = addresses.get(fno,0)
    if version != 12 or not 6<=pc<len(code) or struct.unpack_from('<Hi',code,pc-6)!=(97,fno):
        return set()
    calls, pending = set(), set()
    words=set(re.findall(r'\w+',body))
    while pc+2 <= len(code):
        op, = struct.unpack_from('<H',code,pc)
        desc = aincheck.OPCODES_V12.get(op)
        if not desc or desc[0] in ('FUNC','ENDFUNC','EOF'):
            break
        name,argc=desc
        if pc+2+4*argc>len(code):
            break
        arg=struct.unpack_from('<i',code,pc+2)[0] if argc else None
        if name=='CALLFUNC':
            calls.add(arg)
        elif name=='PUSH':
            target=INDEX.by_func_no.get(arg)
            if target and '::' in target['name']:
                bits=target['name'].split('::')
                member=bits[-2] if bits[-1] in ('get','set','add','remove') else bits[-1]
                if member in words:
                    pending.add(arg)
        elif name in ('CALLMETHOD','DG_NEW_FROM_METHOD'):
            calls.update(pending)
            pending.clear()
        pc += 2+4*argc
    return calls


def extract_direct_dep_funcs(f, patch_text=None):
    """提取函数体内直接调用到的基底函数（用于依赖联动复验，去重且排除自身）。"""
    if patch_text is not None:
        txt = patch_text
    else:
        pp = patch_path(f)
        if os.path.isfile(pp) and not patch_marked_comments(pp) and patch_target(patch_relpath(pp)) is f:
            txt = read_patch(pp)[1]
        else:
            txt = INDEX.source(f)
    brace = txt.find('{')
    if brace < 0:
        return []
    body = _strip_jaf_comments_and_strings(txt[brace + 1:])
    self_key = f['identity_key']
    cls = f['name'].split('::', 1)[0] if '::' in f['name'] else ''
    found = {}

    def _add_unique(name, allow_twin=False):
        cands = INDEX.by_name.get(name)
        if not cands:
            return False
        if len(cands) == 1:
            targets = cands
        elif allow_twin and len(cands) == 2 and all(c.get('twin') for c in cands):
            targets = cands
        else:
            return False
        for dep in targets:
            if dep['identity_key'] != self_key:
                found[dep['identity_key']] = dep
        return True

    # 合并基底实际目标与源码符号，保留已有的显式依赖。
    for num in _bytecode_calls(f, body):
        dep = INDEX.by_func_no.get(num)
        if dep and dep['identity_key'] != self_key:
            found[dep['identity_key']] = dep
    for m in _JAF_QUAL_CALL_RE.finditer(body):
        _add_unique(m.group(1), allow_twin=True)
    for m in _JAF_BARE_CALL_RE.finditer(body):
        nm = m.group(1)
        if nm in _JAF_CALL_KEYWORDS:
            continue
        if cls and _add_unique(cls + '::' + nm, allow_twin=True):
            continue
        _add_unique(nm)
    if cls:
        for m in _JAF_THIS_MEM_RE.finditer(body):
            mem = m.group(1)
            _add_unique(cls + '::' + mem, allow_twin=True)
            _add_unique(cls + '::' + mem + '::get', allow_twin=True)
    # 对新补丁无法由基底确定的实例方法和重载，保守记录同名候选。
    if code_key(txt) != code_key(INDEX.source(f)):
        members = set(re.findall(r'\.\s*(\w+)', body))
        bare = set(_JAF_BARE_CALL_RE.findall(body)) - _JAF_CALL_KEYWORDS
        for dep in INDEX.funcs:
            name=dep['name']
            parts=name.split('::')
            leaf=parts[-2] if len(parts)>1 and parts[-1] in ('get','set','add','remove') else parts[-1]
            if (name in bare or (len(parts)>1 and leaf in members)) and dep['identity_key']!=self_key:
                found[dep['identity_key']]=dep
    return list(found.values())


def resolve_dep_targets(specs):
    """把 func_no / identity_key / 精确函数名 列表解析为基底函数对象。"""
    out = []
    if not specs:
        return out
    for sp in specs:
        if isinstance(sp, int):
            dep = INDEX.by_func_no.get(sp)
            if dep:
                out.append(dep)
        elif isinstance(sp, str):
            s = sp.strip()
            if not s:
                continue
            if s.isdigit():
                dep = INDEX.by_func_no.get(int(s))
                if dep:
                    out.append(dep)
            elif s in INDEX.by_ikey:
                out.append(INDEX.by_ikey[s])
            else:
                cands = INDEX.by_name.get(s) or []
                if len(cands) == 1:
                    out.append(cands[0])
    return out


def build_dep_hashes(f, patch_by_id=None, extra_deps=None):
    """构造函数的依赖指纹映射 {identity_key: {name, func_no, code_hash}}。"""
    p_text = patch_by_id.get(f['id']) if patch_by_id else None
    deps = {d['identity_key']: d for d in extract_direct_dep_funcs(f, p_text)}
    for d in resolve_dep_targets(extra_deps):
        if d['identity_key'] != f['identity_key']:
            deps[d['identity_key']] = d
    out = {}
    for dkey in sorted(deps.keys()):
        dep = deps[dkey]
        dp_text = patch_by_id.get(dep['id']) if patch_by_id else None
        out[dkey] = dict(
            name=dep['name'],
            func_no=dep.get('func_no'),
            code_hash=current_func_code_hash(dep, dp_text),
        )
    return out


def _make_dep_hash_resolver(patch_by_id=None):
    memo = {}

    def _resolve(dep_key):
        if dep_key in memo:
            return memo[dep_key]
        dep = INDEX.by_ikey.get(dep_key)
        if dep is None:
            memo[dep_key] = None
            return None
        p_text = patch_by_id.get(dep['id']) if patch_by_id else None
        h = current_func_code_hash(dep, p_text)
        memo[dep_key] = h
        return h

    return _resolve


def _effective_verify_map(patches=None):
    """仅对已登记在 verified.json 中的函数计算生效状态（含源码/依赖/EX/编译器联动复验），O(已登记数)。"""
    ldata = LEDGER.load()
    recs = ldata.get('records') or {}
    if not recs:
        return {}, ldata
    patch_by_id = {}
    if patches is None:
        patches = list_patches()
    for p in patches:
        if p['kind'] == 'code':
            tf = patch_target(p['file'])
            if tf is not None:
                patch_by_id[tf['id']] = p['text']
    env_ctx = current_verify_env()
    dep_resolver = _make_dep_hash_resolver(patch_by_id)
    eff = {}
    for f in INDEX.funcs:
        ikey = f.get('identity_key')
        if ikey in recs:
            chash = current_func_code_hash(f, patch_by_id.get(f['id']))
            st, rec, reasons = LEDGER.get_status_detail(
                ikey, chash, ldata, env_ctx=env_ctx, dep_hash_resolver=dep_resolver
            )
            eff[ikey] = (st, rec, reasons)
    return eff, ldata


def api_status(busy=False):
    st = load_state()
    problem = project_problem(st)
    if not busy and st.get('build_sha') and (problem or st.get('build_root_sha') != st.get('root_sha')):
        forget_build(st)
        save_state(st)
    INDEX.load()
    patches = list_patches()
    deployed = st.get('deployed_patches', [])
    root_is_clean = st.get('root_sha') == st.get('clean_sha')
    code_patches = [p for p in patches if p['kind'] in BUILT_KINDS]
    code_files = [p['file'] for p in code_patches]
    dep_hashes = {} if root_is_clean else st.get('deployed_hashes')
    if dep_hashes is not None:
        cur_hashes = {p['file']: hashlib.sha256(p['text'].encode('utf-8')).hexdigest() for p in code_patches}
        # 兼容旧 state.json 以 name 为键的情况
        norm_dep = {}
        file_by_name = {p['name']: p['file'] for p in code_patches}
        for dk, dv in dep_hashes.items():
            norm_dep[dk if dk.endswith('.jaf') else file_by_name.get(dk, dk)] = dv
        pending = sorted(k for k in (set(cur_hashes) | set(norm_dep))
                         if cur_hashes.get(k) != norm_dep.get(k))
    else:
        pending = sorted(set(code_files) ^ set([] if root_is_clean else deployed))
    veff, _ = _effective_verify_map(patches)
    v_verified = sum(1 for st_v, _, _ in veff.values() if workspace_zones.is_full_verified(st_v))
    v_partial = sum(1 for st_v, _, _ in veff.values() if st_v == 'partial_verified')
    v_progress = sum(1 for st_v, _, _ in veff.values() if st_v == 'in_progress')
    v_recheck = sum(1 for st_v, _, _ in veff.values() if st_v == 'recheck')
    diff_verified = sum(1 for f in INDEX.funcs if f.get('rt') == 'diff' and workspace_zones.is_full_verified(veff.get(f.get('identity_key'), ('', None, []))[0]))
    diff_partial = sum(1 for f in INDEX.funcs if f.get('rt') == 'diff' and veff.get(f.get('identity_key'), ('', None, []))[0] == 'partial_verified')
    diff_total = sum(1 for f in INDEX.funcs if f.get('rt') == 'diff')
    return dict(
        functions=len(INDEX.funcs),
        stubs=sum(1 for f in INDEX.funcs if f['stub']),
        project_time=st.get('project_time'),
        stale=bool(problem), stale_reason=problem,
        no_project=not INDEX.funcs,
        patches=[dict(name=p['name'], file=p['file'], kind=p['kind'], zone=p.get('zone', 'engine'), ord=p.get('ord', 0)) for p in patches],
        deployed_patches=[] if root_is_clean else deployed,
        deployed_time=None if root_is_clean else st.get('deployed_time'),
        # 注释补丁不进 AIN，不算“未部署”
        pending=pending,
        build_time=st.get('build_time'),
        roundtrip=(load_roundtrip() or {}).get('summary'),
        verified_summary=dict(verified=v_verified, partial=v_partial, in_progress=v_progress, recheck=v_recheck,
                              diff_verified=diff_verified, diff_partial=diff_partial, diff_total=diff_total),
        busy=busy,
        read_only=READ_ONLY,
        version=INDEX.version,
        conflicts=[p['name'] for p in patches if p['kind'] == 'conflict'],
        out_jam_exists=os.path.exists(OUT_JAM),
        # 新函数补丁的列表变了，页面要重新取函数列表（它们排在函数列表末尾）
        new_sig='|'.join(p['file'] + ':' + p['name'] for p in patches if p['kind'] == 'new'),
    )


def _zone_allowed(f_zone, zone=None, include_story=False, include_tools=False):
    if zone:
        return f_zone == zone
    if not include_story and f_zone == 'story':
        return False
    if not include_tools and f_zone == 'tools':
        return False
    return True


def api_search(q, mode, zone=None, include_story=False, include_tools=False):
    INDEX.load()
    q = q.strip()
    res = []
    ql = q.lower()
    kinds = {(p['name'], p['ord']): p['kind'] for p in list_patches() if p['kind'] != 'new'}
    if mode == 'text' and q:
        for f in INDEX.funcs:
            if not _zone_allowed(f.get('zone'), zone, include_story, include_tools):
                continue
            lines = INDEX.files[f['file']]
            for k in range(f['start'], f['end'] + 1):
                if q in lines[k]:
                    res.append(dict(id=f['id'], name=f['name'], ord=f['ord'], stub=f['stub'], zone=f.get('zone'),
                                    patched=(f['name'], f['ord']) in kinds, kind=kinds.get((f['name'], f['ord'])),
                                    hit=lines[k].strip()[:120], line=k - f['start']))
                    break
            if len(res) >= 200:
                break
    else:
        exact, prefix, rest = [], [], []
        for f in INDEX.funcs:
            if not _zone_allowed(f.get('zone'), zone, include_story, include_tools):
                continue
            n = f['name'].lower()
            if not ql:
                if (f['name'], f['ord']) in kinds:
                    exact.append(f)
                continue
            if ql not in n:
                continue
            tail = n.rsplit('::', 1)[-1]
            (exact if tail == ql or n == ql else prefix if tail.startswith(ql) else rest).append(f)
        for f in (exact + prefix + rest)[:200]:
            res.append(dict(id=f['id'], name=f['name'], ord=f['ord'], stub=f['stub'], zone=f.get('zone'),
                            patched=(f['name'], f['ord']) in kinds, kind=kinds.get((f['name'], f['ord'])), rt=f.get('rt')))
    return dict(results=res, total=len(res))


NEW_NOTE = ('新声明补丁：可放新函数、已有函数的新参数重载、自定义 struct/class、enum、delegate、全局变量与常量，构建时安全追加到 AIN 末尾。'
            '「还原」会删除这个补丁文件。')

NEW_TEMPLATE = '''\
// 新声明补丁：可写工程里原来没有的函数、重载、自定义结构体/类、枚举、委托、全局变量或常量；
// 也支持「纯类型/纯全局变量/纯常量」补丁（不必包含函数）。保存后和其他补丁一起「构建」「部署」。
//
// 1) 新建自定义 struct / class（支持默认成员初始值、定长数组、构造/析构与方法）：
//   struct RMyBossState {
//       int phase = 1;
//       string tag = "ready";
//       array@int orbs[6];
//       int Power() { return this.phase * 10 + this.orbs.Numof(); }
//   };
//   * 严禁修改游戏已有类（如 Enemy / SceneBattle）的成员变量，以免破坏旧存档；
//     只给已有类追加新方法时，仅声明方法并在类外定义：
//   class SceneBattle { public: int RMyHook(int id); };
//   int SceneBattle::RMyHook(int id) { return 0; }
//
// 2) 新建命名枚举与委托（AIN v12 请用 delegate 代替 functype）：
//   enum RMyPhase { Idle = 0, Enraged = 1 };
//   delegate int RMyCalc(int a, int b);
//
// 3) 末尾追加全局变量 / 常量（支持基础类型、数组、自定义结构体与枚举）：
//   const int TT_MY_FLAG = 8120;
//   int g_rMyCounter = 0;
//   array@int g_rMyTable[16];
//
// 4) 已有函数的新参数重载：只要参数类型列表不同，可直接在此新增重载版本。

int RMyFunction(int x)
{
	return x;
}
'''


def new_function_dict(ent):
    z = workspace_zones.ZONE_BY_ID.get(ent.get('zone') or 'mod', workspace_zones.ZONE_BY_ID['mod'])
    return dict(id=ent['id'], version=INDEX.version, name=ent['name'], ord=0, dup=False, stub=False, file=ent['file'], line=1,
                zone=z['id'], zone_label=z['label'], zone_icon=z['icon'],
                original=None, source=ent['text'], patched=True, kind='new', is_new=True, rt=None,
                rt_note=NEW_NOTE)


def api_function(fid, new_zone=None):
    INDEX.load()
    if fid in ('new', None):
        if READ_ONLY:
            return dict(error=READ_ONLY_MSG)
        zid = 'story' if new_zone == 'story' else 'mod'
        z = workspace_zones.ZONE_BY_ID[zid]
        return dict(id=None, version=INDEX.version, name='新剧情函数' if zid == 'story' else '新函数',
                    ord=0, dup=False, stub=False, file=None, line=1,
                    zone=z['id'], zone_label=z['label'], zone_icon=z['icon'],
                    original=None, source=NEW_TEMPLATE, patched=False, kind='new', is_new=True, rt=None, rt_note='')
    idx_id = int(fid)
    if idx_id < 0:
        return dict(error='无效的函数编号。')
    if idx_id >= len(INDEX.funcs):
        ent = find_new(fid)
        if ent is None:
            return dict(error='没有这个新函数补丁（可能已被删除）。')
        return new_function_dict(ent)
    f = INDEX.funcs[idx_id]
    original = INDEX.source(f)
    pp, conflict = patch_locations(f)
    if conflict:
        return dict(error=conflict)
    patched = os.path.exists(pp)
    rel = patch_relpath(pp) if patched else None
    if patched and patch_target(rel) is not f:
        return dict(error='文件归属冲突，请检查 ' + patch_display(rel))
    source = read_patch(pp)[1] if patched else original
    kind = patch_kind(rel, source) if patched else None
    note = {'comment': COMMENT_NOTE, 'stale': STALE_NOTE, 'conflict': CONFLICT_NOTE}.get(kind) or rt_note(f)
    z = workspace_zones.ZONE_BY_ID.get(f.get('zone', 'engine'), workspace_zones.ZONE_BY_ID['engine'])
    chash = current_func_code_hash(f, source if (patched and kind == 'code') else None)
    vst, vrec, vreasons = LEDGER.get_status_detail(
        f['identity_key'], chash, env_ctx=current_verify_env(), dep_hash_resolver=_make_dep_hash_resolver()
    )
    return dict(id=f['id'], version=INDEX.version, func_no=f['func_no'], name=f['name'], ord=f['ord'], sig_ord=f.get('sig_ord', 0),
                dup=f['dup'], twin=f.get('twin', False), stub=f['stub'], file=f['file'],
                zone=z['id'], zone_label=z['label'], zone_icon=z['icon'], zone_overridden=bool(f.get('zone_overridden')),
                identity_key=f['identity_key'],
                verify_status=vst, verify_label=workspace_zones.STATUS_LABELS.get(vst, ''), verify_record=vrec,
                verify_reasons=vreasons,
                line=f['start'] + 1, original=original if patched else None, source=source,
                patched=patched, patch_file=rel, kind=kind, rt=f.get('rt'), rt_note=note)


def api_index():
    """全部函数的精简列表（页面自己做函数名搜索和工程分区浏览）。
    每项 [名称, 标记, 分区序号, func_no, 验证标记]：
      标记：s=无法反编译，o=往返验证通过，d=未通过，f=暂不支持编译，n=新函数补丁；
      验证标记：''=未记，'v'=整函数通过，'l'=局部分支通过，'p'=重构中，'r'=源码已变需复验。"""
    INDEX.load()
    patches = list_patches()
    veff, _ = _effective_verify_map(patches)
    patched_ids = set()
    for p in patches:
        if p['kind'] != 'new':
            tf = patch_target(p['file'])
            if tf is not None:
                patched_ids.add(tf['id'])
    zstats = {z['id']: dict(z, total=0, diff=0, patched=0, verified=0, partial=0, recheck=0) for z in workspace_zones.ZONES}
    res = []
    for f in INDEX.funcs:
        rt = f.get('rt')
        code = 's' if f['stub'] else 'o' if rt == 'ok' else 'd' if rt == 'diff' else 'f' if rt else ''
        zid = f.get('zone', 'engine')
        zi = workspace_zones.ZONE_INDEX[zid]
        vst = veff.get(f.get('identity_key'), ('', None, []))[0]
        vc = workspace_zones.STATUS_VCODE.get(vst, '')
        res.append([f['name'], code, zi, f.get('func_no'), vc])
        zs = zstats[zid]
        zs['total'] += 1
        if rt == 'diff':
            zs['diff'] += 1
        if f['id'] in patched_ids:
            zs['patched'] += 1
        if workspace_zones.is_full_verified(vst):
            zs['verified'] += 1
        elif vst == 'partial_verified':
            zs['partial'] += 1
        elif vst == 'recheck':
            zs['recheck'] += 1
    ents = new_entries(patches)
    for e in ents:
        zid = e.get('zone') or 'mod'
        if zid not in zstats:
            zid = 'mod'
        zi = workspace_zones.ZONE_INDEX[zid]
        res.append([e['name'], 'n', zi, None, ''])
        zstats[zid]['total'] += 1
        zstats[zid]['patched'] += 1
    zones_out = [zstats[z['id']] for z in workspace_zones.ZONES]
    return dict(version=INDEX.version, funcs=res, zones=zones_out,
                new_sig='|'.join(e['file'] + ':' + e['name'] for e in ents))


def split_terms(q):
    """空格分开的多个词；"..." 里的空格算词的一部分。"""
    terms = [a or b for a, b in re.findall(r'"([^"]+)"|(\S+)', q)]
    return [t.lower() for t in terms if t]


def api_find(q, limit=150, zone=None, include_story=False, include_tools=False):
    """代码搜索：每个词都要在函数里出现（不区分大小写）。补丁过的函数搜补丁里的文本（含注释）。
    默认排除剧情脚本(story)与调试工具(tools)，可通过参数覆盖或限定具体分区。"""
    terms = split_terms(q)
    excluded = []
    if not zone:
        if not include_story:
            excluded.append('story')
        if not include_tools:
            excluded.append('tools')
    if not terms:
        return dict(results=[], total=0, truncated=False, excluded_zones=excluded)
    INDEX.load_lower()
    patched = {}
    all_patches = list_patches()
    for p in all_patches:
        f = patch_target(p['file'])
        if f is not None:
            patched[f['id']] = p['text']
    res = []
    total = 0

    def scan(f, lines):
        nonlocal total
        low = [l.lower() for l in lines]
        whole = '\n'.join(low)
        if not all(t in whole for t in terms):
            return
        hits = []
        count = 0
        for k, l in enumerate(low):
            if any(t in l for t in terms):
                count += 1
                if len(hits) < 6:
                    hits.append([k + 1, lines[k].strip()[:200]])
        total += 1
        name_hit = any(t in f['name'].lower() for t in terms)
        res.append(dict(id=f['id'], name=f['name'], ord=f['ord'], zone=f.get('zone'),
                        count=count, hits=hits, name_hit=name_hit, lines=len(lines)))

    for fname, text in INDEX.lower.items():
        funcs = INDEX.by_file.get(fname, [])
        allowed = [f for f in funcs if _zone_allowed(f.get('zone'), zone, include_story, include_tools)]
        if not allowed:
            continue
        file_ok = all(t in text for t in terms)
        for f in allowed:
            if f['id'] in patched:
                scan(f, patched[f['id']].split('\n'))
            elif file_ok and not f['stub']:
                lines = INDEX.files[fname][f['start']:f['end'] + 1]
                scan(f, lines)
    for e in new_entries(all_patches):
        ez = e.get('zone') or 'mod'
        if _zone_allowed(ez, zone, include_story, include_tools):
            scan(dict(e, ord=0, zone=ez), e['text'].split('\n'))
    # 名字也命中的排前面，其次按命中行数
    res.sort(key=lambda r: (not r['name_hit'], -r['count'], r['lines']))
    return dict(results=res[:limit], total=total, truncated=total > limit, terms=terms,
                zone=zone or '', excluded_zones=excluded)


def api_jam(fid, limit=4000):
    INDEX.load()
    if fid in ('new', None) or int(fid) < 0 or int(fid) >= len(INDEX.funcs):
        return dict(found=False, text='新函数补丁里的函数不在 out.jam 里（构建时由编译器生成）。')
    INDEX.load_jam()
    f = INDEX.funcs[int(fid)]
    for cand in jam_names(f):
        rng = INDEX.jam.get(cand)
        if rng and INDEX.jam_path:
            line_no, start, end = rng
            with open(INDEX.jam_path, 'rb') as fh:
                fh.seek(start)
                data = fh.read(end - start)
            lines = data.decode('utf-8', 'replace').replace('\r\n', '\n').split('\n')
            while lines and not lines[-1].strip():
                lines.pop()
            return dict(found=True, name=cand, line=line_no + 1, text='\n'.join(lines[:limit]),
                        truncated=len(lines) > limit, total=len(lines))
    return dict(found=False, text='没有找到这个函数的字节码（请确认已刷新工程或存在 out.jam）。')


def api_save_new(body):
    if problem := project_problem(load_state(), body):
        return dict(ok=False, output=problem)
    if READ_ONLY:
        return dict(ok=False, output=READ_ONLY_MSG)
    src = body['source'].replace('\r\n', '\n').rstrip('\n') + '\n'
    ent = find_new_req(body)
    if (body.get('file') or body.get('id') is not None) and ent is None:
        return dict(ok=False, output='没有这个新函数补丁（可能已被删除），请重新新建。')
    names, err = check_new_source(src, ent['file'] if ent else None)
    if err:
        return dict(ok=False, output='没有保存：\n' + err)
    fn = ent['file'] if ent else new_file_name(names[0], zone=body.get('new_zone') or body.get('zone'))
    atomic_text(patch_abspath(fn), HEADER + names[0] + '\n' + NEW_MARK + '\n' + src)
    new = next((e for e in new_entries() if e['file'] == fn), None)
    summary = _new_decl_summary(extract_new_decls(src))
    out = '已保存新声明补丁 %s（%s）\n「构建」「部署」后进入游戏。' % (patch_display(fn), summary)
    return dict(ok=True, patched=True, kind='new', is_new=True, id=new['id'] if new else None,
                name=names[0], file=fn, zone=(new['zone'] if new else 'mod'), output=out)


def api_save(body):
    if problem := project_problem(load_state(), body):
        return dict(ok=False, output=problem)
    INDEX.load()
    if is_new_request(body):
        return api_save_new(body)
    f = INDEX.funcs[int(body['id'])]
    src = body['source'].replace('\r\n', '\n').rstrip('\n') + '\n'
    path, conflict = patch_locations(f)
    if conflict:
        return dict(ok=False, output=conflict)
    rel = patch_relpath(path)
    if not signature_matches(f, src):
        return dict(ok=False, output='补丁名称或参数类型与打开的函数不一致。新增重载请使用新建补丁。')
    if os.path.isfile(path):
        if patch_target(rel) is not f:
            return dict(ok=False, output='补丁文件归属冲突，已阻止覆盖。')
        if READ_ONLY and not patch_marked_comments(path):
            return dict(ok=False, output=READ_ONLY_MSG)
        if patch_kind(rel, read_patch(path)[1]) == 'conflict' and not body.get('resolve_conflict'):
            return dict(ok=False, output='请对照最新基底合并修改，再确认解决冲突。')
    if src.strip() == INDEX.source(f).strip():
        if os.path.exists(path):
            os.remove(path)
        return dict(ok=True, patched=False, output='内容与原始源码相同，未保存补丁。')
    comments_only = not f.get('stub') and code_key(src) == code_key(INDEX.source(f))
    if READ_ONLY and not comments_only:
        return dict(ok=False, output='只读浏览模式下仅允许保存纯注释（不得改动代码逻辑）；如需放弃代码修改请点「还原」。')
    if not comments_only:
        if f.get('stub'):
            return dict(ok=False, output='该函数无法反编译（stub），为防止误覆盖手写汇编，编辑器已禁止直接保存代码补丁。')
        rt_val = str(f.get('rt') or '')
        if rt_val.startswith('fail'):
            return dict(ok=False, output='该函数含有编译器暂不支持的语法（%s），无法安全重编译；仅允许保存纯注释。' % rt_val)
    was_code = os.path.exists(path) and not patch_marked_comments(path)
    meta_line = (KIND_MARK + '\n') if comments_only else (BASE_MARK + base_code_hash(f) + '\n')
    atomic_text(path, HEADER + f['name'] + '\n' + meta_line + src)
    KIND_CACHE.clear()
    disp = patch_display(patch_relpath(patch_path(f)))
    if comments_only:
        out = '已保存为注释补丁 %s\n%s' % (disp, COMMENT_NOTE)
        if was_code and f['name'] in load_state().get('deployed_patches', []):
            out += ('\n注意：游戏里现在是这个函数重新编译后的版本；下次「构建」「部署」后会换回原版代码'
                    '（代码逻辑相同，只是不再重新编译）。')
        return dict(ok=True, patched=True, kind='comment', output=out)
    out = '已保存代码补丁 %s（已记录当前基底指纹，外部 AIN 更新时将自动检测冲突）' % disp
    if f.get('rt') == 'diff':
        out += '\n' + RT_WARN['diff']
    return dict(ok=True, patched=True, kind='code', output=out)


def api_revert(body):
    if problem := project_problem(load_state(), body):
        return dict(ok=False, output=problem)
    INDEX.load()
    if is_new_request(body):
        if READ_ONLY:
            return dict(ok=False, output=READ_ONLY_MSG)
        ent = find_new_req(body)
        if ent is None:
            return dict(ok=True, output='这个新函数还没有保存，没有补丁文件。')
        path = patch_abspath(ent['file'])
        safe_name = ent['file'].replace('/', '__').replace('\\', '__')
        bak = os.path.join(BACKUP, 'deleted-%s-%s' % (time.strftime('%Y%m%d-%H%M%S'), safe_name))
        shutil.copyfile(path, bak)
        os.remove(path)
        return dict(ok=True, output='已删除新函数补丁 %s（副本在 backup\\%s）。' % (
            patch_display(ent['file']), os.path.basename(bak)))
    f = INDEX.funcs[int(body['id'])]
    path, conflict = patch_locations(f)
    if conflict:
        return dict(ok=False, output=conflict)
    if os.path.exists(path):
        if patch_target(patch_relpath(path)) is not f:
            return dict(ok=False, output='补丁文件归属冲突，已阻止删除。')
        if READ_ONLY and not patch_marked_comments(path):
            return dict(ok=False, output=READ_ONLY_MSG)
        os.remove(path)
        KIND_CACHE.clear()
        remaining, conflict = patch_locations(f)
        if conflict or os.path.isfile(remaining):
            return dict(ok=False, output=conflict or '仍有活动补丁，请重新加载核对。')
        return dict(ok=True, output='已删除补丁，恢复为原始源码。')
    return dict(ok=True, output='未找到活动补丁，当前为原始源码。')


def _report_proof(f, status, evidence, chash, env, deps):
    """报告路径相对游戏根目录。整函数和局部证据不得互换。"""
    from pathlib import Path
    path = (Path(ROOT) / evidence).resolve()
    if (not evidence or not path.is_relative_to(Path(ROOT).resolve())
            or path.suffix.lower() != '.json' or not path.is_file() or path.stat().st_size>8_000_000):
        raise ValueError('请选择当前工程中的验证报告 JSON')
    raw = path.read_bytes()
    report = json.loads(raw.decode('utf-8-sig'))
    n = f['func_no']
    mode = 'B' if status == 'roundtrip_verified' else 'C'
    cfg = report['env']
    if (cfg['base_ain_sha256']!=env['base_sha'] or cfg['ex_sha256']!=env['ex_sha']
            or cfg['sys4c_sha256']!=sha256_cached(SYS4C) or cfg['sys4dc_sha256']!=sha256_cached(SYS4DC)):
        raise ValueError('报告的 AIN、EX 或编译器已过期')
    if not (report['passed'] is True and not report.get('errors') and n in report['target_fnos']
            and report['case_version'] and report['comparisons']['A_vs_'+mode]['ok']):
        raise ValueError('报告未通过或与验证范围不符')
    av,cv = report['variants']['A'],report['variants'][mode]
    build=cv['build']
    if not all(v['build']['gate_ok'] and v['run']['run_ok'] and v['run']['rc']==0 for v in (av,cv)):
        raise ValueError('报告缺少成功的安全门或 VM 执行')
    if (av['run']['kv'].get('PROBE_DONE')!='OK' or av['run']['kv']!=cv['run']['kv']
            or build['ain_sha256']==av['build']['ain_sha256']):
        raise ValueError('缺少有效的独立候选对照')
    if report.get('scope','full') != ('partial' if status=='partial_verified' else 'full'):
        raise ValueError('局部与整函数证据不能混用')
    if status=='scene_verified' and not report.get('scene'):
        raise ValueError('请选择包含场景实测记录的报告')
    if status=='partial_verified':
        if not build.get('checked_split') or chash != base_code_hash(f):
            raise ValueError('缺少与当前基底一致的局部试拆证据')
    else:
        patch=next((p for p in build['patches'] if p.get('func_no')==n),None)
        if not patch or patch['identity_key']!=f['identity_key'] or patch['code_hash']!=chash:
            raise ValueError('报告未编入当前函数源码')
        if not any(t['func_no']==n and t['replaced'] for t in build['tested_funcs']):
            raise ValueError('报告未替换目标入口')
    inputs={p.get('identity_key'):p.get('code_hash') for p in build['patches']}
    for key,dep in deps.items():
        if dep['code_hash']=='conflict' or dep['code_hash']!=inputs.get(key,base_code_hash(INDEX.by_ikey[key])):
            raise ValueError('报告不包含当前依赖：'+dep['name'])
    return report['case_version'],hashlib.sha256(raw).hexdigest()


def api_verify(body):
    """分级登记/更新/清除函数的重构与行为验证记录（存入 verified.json，不修改游戏文件）。"""
    st = load_state()
    if problem := project_problem(st, body):
        return dict(ok=False, output=problem)
    INDEX.load()
    fid = body.get('id')
    if fid is None or is_new_request(body):
        return dict(ok=False, output='仅支持对基底函数登记重构验证记录。')
    idx_id = int(fid)
    if idx_id < 0 or idx_id >= len(INDEX.funcs):
        return dict(ok=False, output='无效的函数编号。')
    f = INDEX.funcs[idx_id]
    old = LEDGER.load()['records'].get(f['identity_key']) or {}
    status = workspace_zones.normalize_verify_status(body.get('status') or 'keep')
    note = body.get('note', old.get('note',''))
    zone_override = body.get('zone_override')
    if zone_override is not None and zone_override not in ('','auto',*workspace_zones.ZONE_IDS):
        return dict(ok=False,output='未知分区')
    chash = current_func_code_hash(f)
    env_ctx = current_verify_env()
    evidence_path = (body.get('evidence_path') or '').strip()
    case_version = evidence_sha = ''
    full = workspace_zones.FULL_VERIFIED_STATUSES | {'partial_verified'}
    if status not in full | {'keep','none','in_progress'}:
        return dict(ok=False,output='未知验证状态')
    if status in full:
        if body.get('confirm_verification') is not True or chash=='conflict' or not all(env_ctx.values()):
            return dict(ok=False,output='请先核对环境和补丁，明确确认本次复验并选择新报告。')
        extra = body.get('deps',old.get('explicit_deps',[]))
        if not isinstance(extra,list) or len(resolve_dep_targets(extra))!=len(extra):
            return dict(ok=False,output='存在无法解析的显式依赖，请按 FUNC 指定。')
        explicit = sorted({it['identity_key'] for it in resolve_dep_targets(extra)})
        deps = build_dep_hashes(f, extra_deps=explicit)
        try:
            case_version,evidence_sha = _report_proof(f,status,evidence_path,chash,env_ctx,deps)
            if old.get('evidence_sha')==evidence_sha:
                raise ValueError('该报告已经登记，请使用新报告复验，或只保存备注。')
        except (ValueError,OSError,KeyError,TypeError,AttributeError,OverflowError) as e:
            return dict(ok=False,output='验证报告无法登记：'+str(e))
    else:
        deps, explicit = {}, old.get('explicit_deps',[])
    if zone_override is not None:
        ZONE_OVERRIDES.set_override(f, zone_override)
        ov_map = ZONE_OVERRIDES.get_map()
        f['zone'] = workspace_zones.classify_function(f, overrides=ov_map)
        f['zone_overridden'] = f['identity_key'] in ov_map
    if status=='keep':
        rec=LEDGER.annotate(f,note)
    else:
        rec=LEDGER.set_record(f,status,note,chash,base_sha=st['clean_sha'],
            evidence_path=evidence_path,ex_sha=env_ctx['ex_sha'],compiler_sha=env_ctx['compiler_sha'],
            dep_hashes=deps,case_version=case_version,evidence_sha=evidence_sha,explicit_deps=explicit)
    eff_st, eff_rec, eff_reasons = LEDGER.get_status_detail(
        f['identity_key'], chash, env_ctx=env_ctx, dep_hash_resolver=_make_dep_hash_resolver()
    )
    lbl = workspace_zones.STATUS_LABELS.get(eff_st, '')
    z = workspace_zones.ZONE_BY_ID[f['zone']]
    if status=='keep':
        msg='已保留原验证状态和证据，仅更新备注与分区。'
    elif rec is None:
        msg = '已清除 %s 的验证台账记录。' % f['name']
    else:
        msg = '已将 %s（FUNC %s）标记为「%s」（已锁定 %d 个直接依赖、EX 与编译器指纹）。' % (
            f['name'], f.get('func_no'), lbl, len(deps)
        )
    return dict(ok=True, verify_status=eff_st, verify_label=lbl, verify_record=eff_rec,
                verify_reasons=eff_reasons,
                zone=z['id'], zone_label=z['label'], zone_icon=z['icon'],
                zone_overridden=bool(f.get('zone_overridden')), output=msg)


def api_zone_override(body):
    """按函数稳定身份键设置或清除人工工程分区（防止新增剧情写回后归区漂移）。"""
    st = load_state()
    if problem := project_problem(st, body):
        return dict(ok=False, output=problem)
    INDEX.load()
    fid = body.get('id')
    if fid is None or is_new_request(body):
        return dict(ok=False, output='仅支持对基底函数设置人工分区归属。')
    idx_id = int(fid)
    if idx_id < 0 or idx_id >= len(INDEX.funcs):
        return dict(ok=False, output='无效的函数编号。')
    f = INDEX.funcs[idx_id]
    zid = (body.get('zone') or 'auto').strip()
    try:
        ZONE_OVERRIDES.set_override(f, zid)
    except ValueError as e:
        return dict(ok=False, output=str(e))
    ov_map = ZONE_OVERRIDES.get_map()
    f['zone'] = workspace_zones.classify_function(f, overrides=ov_map)
    f['zone_overridden'] = f['identity_key'] in ov_map
    z = workspace_zones.ZONE_BY_ID[f['zone']]
    msg = ('已恢复 %s 为自动分区（%s %s）。' if not f['zone_overridden']
           else '已将 %s 固定归入分区「%s %s」（按身份键持久化）。') % (f['name'], z['icon'], z['label'])
    return dict(ok=True, zone=z['id'], zone_label=z['label'], zone_icon=z['icon'],
                zone_overridden=bool(f.get('zone_overridden')), output=msg)


def api_writeback(body):
    if READ_ONLY:
        return dict(ok=False, output=READ_ONLY_MSG)
    if game_running():
        return dict(ok=False, output='游戏正在运行，请先关闭游戏再写回 out.jam。')
    if not os.path.exists(OUT_JAM):
        return dict(ok=False, output='未找到 alice-tools-0.10.0\\out.jam。')
    st = load_state()
    if problem := project_problem(st, body):
        return dict(ok=False, output=problem)
    if sha256(GAME_AIN) != st.get('deployed_sha'):
        return dict(ok=False, output='当前游戏目录的 Rance10.ain 不是由编辑器最新部署的产物，请先「构建」并「部署到游戏」后再写回 out.jam。')
    all_patches = list_patches()
    conflicts = [p['name'] for p in all_patches if p['kind'] == 'conflict']
    if conflicts:
        return dict(ok=False, output='存在基底冲突补丁，禁止写回 out.jam：' + '、'.join(conflicts))
    if st.get('deployed_digest') and st.get('deployed_digest') != patch_digest(all_patches):
        return dict(ok=False, output='部署之后补丁目录有改动，请先重新「构建」并「部署到游戏」后再写回 out.jam。')

    dry = bool(body.get('dry_run'))
    require_synced = body.get('require_synced', True)
    sync_ain = body.get('sync_ain', True)
    archive_patches = body.get('archive_patches', True)
    auto_refresh = body.get('auto_refresh', True)

    ok, rep, stats = writeback_outjam.run_writeback(
        ALICE, CLEAN, GAME_AIN, OUT_JAM, BACKUP,
        dry_run=dry, require_synced=require_synced, sync_deployed_ain=sync_ain,
    )
    if not ok or dry:
        return dict(ok=ok, output=rep, stats=stats)

    # 闭环收尾：归档已合入的代码/新函数补丁（保留注释补丁），同步干净基底与状态，并刷新工程
    tail_lines = []
    archived = []
    if archive_patches:
        to_archive = [p for p in all_patches if p['kind'] in BUILT_KINDS]
        if to_archive:
            arch_dir = os.path.join(BACKUP, 'written-back-' + time.strftime('%Y%m%d-%H%M%S'))
            os.makedirs(arch_dir, exist_ok=True)
            for p in to_archive:
                src_p = patch_abspath(p['file'])
                if os.path.exists(src_p):
                    dst_p = os.path.join(arch_dir, *p['file'].split('/'))
                    os.makedirs(os.path.dirname(dst_p), exist_ok=True)
                    shutil.move(src_p, dst_p)
                    archived.append(p['file'])
            stats['archived_dir'] = os.path.basename(arch_dir)
            stats['archived_patches'] = archived
            tail_lines.append('已归档并清理 %d 个已写回补丁至 backup\\%s：%s' % (
                len(archived), os.path.basename(arch_dir), '、'.join(archived)))

    # 同步 work\clean.ain 与 state.json（以最新同步的 Rance10.ain 为新干净基底）
    new_root_sha = sha256(GAME_AIN)
    shutil.copyfile(GAME_AIN, CLEAN)
    st = load_state()
    st['clean_sha'] = new_root_sha
    st['root_sha'] = new_root_sha
    forget_build(st)
    for k in ('deployed_sha', 'deployed_time', 'deployed_patches', 'deployed_digest',
              'deployed_hashes', 'build_sha', 'build_time', 'build_patches', 'build_digest',
              'base_sj_of'):
        st.pop(k, None)
    save_state(st)
    KIND_CACHE.clear()
    with INDEX.jam_lock:
        INDEX.jam = None
        INDEX.jam_mtime = None
    stats['clean_sha'] = new_root_sha
    tail_lines.append('已更新干净基底 clean.ain（SHA256 %s）。' % new_root_sha[:16])

    # 记录随本次写回的新剧情函数，刷新后按身份键自动固定为 story 分区，防止落入 remaining.jaf 后归区漂移
    story_new_sigs = set()
    for p in all_patches:
        if p['kind'] == 'new' and p.get('zone') == 'story':
            for fn_nm, pkey in extract_new_decls(p['text'])['functions']:
                story_new_sigs.add((fn_nm, pkey))

    if auto_refresh:
        rlogs = []
        try:
            refresh_project(st, rlogs.append)
            INDEX.load()
            if story_new_sigs:
                pinned = 0
                for f in INDEX.funcs:
                    if (f['name'], f.get('sig_key', '')) in story_new_sigs and f.get('zone') != 'story':
                        ZONE_OVERRIDES.set_override(f, 'story')
                        f['zone'] = 'story'
                        f['zone_overridden'] = True
                        pinned += 1
                if pinned:
                    tail_lines.append('已自动将 %d 个新写回的剧情函数按身份键固定归入「📖 剧情脚本」分区。' % pinned)
            stats['refreshed'] = True
            stats['functions'] = len(INDEX.funcs)
            tail_lines.append('工程已自动刷新（%d 个函数）：\n  ' % len(INDEX.funcs) + '\n  '.join(rlogs))
        except Exception as e:
            stats['refreshed'] = False
            tail_lines.append('注意：写回与基底同步均已成功，但自动刷新工程失败，请手动点「刷新工程」：%s' % e)
    else:
        stats['refreshed'] = False
        tail_lines.append('提示：已跳过自动刷新，建议点右上角「刷新工程」更新反编译视图。')

    return dict(ok=True, output=rep + '\n' + '\n'.join(tail_lines), stats=stats)


def api_refresh(body):
    st = load_state()
    sync_clean(st)
    msgs = []
    refresh_project(st, msgs.append)
    INDEX.load()
    return dict(ok=True, output='\n'.join(msgs) + '\n工程已刷新：%d 个函数。' % len(INDEX.funcs))


# ----------------------------------------------------------------- IDE 智能接口（只读，不抢构建锁）

def _new_patch_list_safe():
    try:
        return [p for p in list_patches() if p['kind'] == 'new']
    except Exception:
        return []


def api_ide_complete(body):
    sym = ensure_symbols()
    return sym.complete(
        body.get('source', ''), int(body.get('line', 0)), int(body.get('ch', 0)),
        body.get('func_name', ''), new_patches=_new_patch_list_safe(),
    )


def api_ide_hover(body):
    sym = ensure_symbols()
    return sym.hover(
        body.get('source', ''), int(body.get('line', 0)), int(body.get('ch', 0)),
        body.get('func_name', ''), new_patches=_new_patch_list_safe(),
    )


def api_ide_definition(body):
    sym = ensure_symbols()
    return sym.definition(
        body.get('source', ''), int(body.get('line', 0)), int(body.get('ch', 0)),
        body.get('func_name', ''), new_patches=_new_patch_list_safe(),
    )


def api_ide_signature(body):
    sym = ensure_symbols()
    return sym.signature(
        body.get('source', ''), int(body.get('line', 0)), int(body.get('ch', 0)),
        body.get('func_name', ''), new_patches=_new_patch_list_safe(),
    )


def api_ide_symbol(name):
    sym = ensure_symbols()
    return sym.symbol_detail(name)


def api_ide_symbols():
    sym = ensure_symbols()
    return dict(
        symbols=sym.quick_symbols(),
        stats=dict(
            classes=len(sym.classes), enums=len(sym.enums),
            delegates=len(sym.delegates), globals=len(sym.globals),
            hlls=len(sym.hlls), build_ms=sym.build_ms,
        ),
    )


# ----------------------------------------------------------------- HTTP

class Handler(BaseHTTPRequestHandler):
    server_version = 'jaf-editor'

    def log_message(self, fmt, *args):
        pass

    def send_json(self, obj, code=200):
        data = json.dumps(obj, ensure_ascii=False).encode('utf-8')
        self.send_response(code)
        self.send_header('Content-Type', 'application/json; charset=utf-8')
        self.send_header('Content-Length', str(len(data)))
        self.send_header('Cache-Control', 'no-store')
        self.end_headers()
        self.wfile.write(data)

    def host_ok(self):
        host = (self.headers.get('Host') or '').split(':')[0]
        return host in ('127.0.0.1', 'localhost')

    def do_GET(self):
        if not self.host_ok():
            return self.send_json(dict(error='forbidden'), 403)
        u = urlparse(self.path)
        q = parse_qs(u.query)
        try:
            if u.path in ('/', '/index.html'):
                data = open(os.path.join(ED, 'index.html'), 'rb').read()
                self.send_response(200)
                self.send_header('Content-Type', 'text/html; charset=utf-8')
                self.send_header('Content-Length', str(len(data)))
                self.send_header('Cache-Control', 'no-store')
                self.end_headers()
                self.wfile.write(data)
            elif u.path.startswith('/vendor/'):
                rel = u.path[len('/vendor/'):].lstrip('/')
                full = os.path.realpath(os.path.join(VENDOR, *rel.split('/')))
                vroot = os.path.realpath(VENDOR)
                if not (full == vroot or full.startswith(vroot + os.sep)) or not os.path.isfile(full):
                    return self.send_json(dict(error='not found'), 404)
                ctype = 'text/css; charset=utf-8' if full.endswith('.css') else \
                        'application/javascript; charset=utf-8' if full.endswith('.js') else \
                        'application/octet-stream'
                data = open(full, 'rb').read()
                self.send_response(200)
                self.send_header('Content-Type', ctype)
                self.send_header('Content-Length', str(len(data)))
                self.send_header('Cache-Control', 'public, max-age=86400')
                self.end_headers()
                self.wfile.write(data)
            # 只读的请求不等全局锁：检查/构建/刷新要占用好几秒到半分钟
            elif u.path == '/api/status':
                if LOCK.acquire(blocking=False):
                    try:
                        self.send_json(api_status())
                    finally:
                        LOCK.release()
                else:
                    self.send_json(api_status(busy=True))
            elif u.path == '/api/search':
                self.send_json(api_search(
                    q.get('q', [''])[0], q.get('mode', ['name'])[0],
                    zone=(q.get('zone', [''])[0] or None),
                    include_story=q.get('include_story', ['0'])[0] == '1',
                    include_tools=q.get('include_tools', ['0'])[0] == '1',
                ))
            elif u.path == '/api/function':
                if 'id' not in q:
                    return self.send_json(dict(error='missing id'), 400)
                self.send_json(api_function(q['id'][0], new_zone=(q.get('zone', [''])[0] or None)))
            elif u.path == '/api/jam':
                if 'id' not in q:
                    return self.send_json(dict(error='missing id'), 400)
                self.send_json(api_jam(q['id'][0], 200000 if q.get('all') else 4000))
            elif u.path == '/api/index':
                self.send_json(api_index())
            elif u.path == '/api/find':
                self.send_json(api_find(
                    q.get('q', [''])[0],
                    zone=(q.get('zone', [''])[0] or None),
                    include_story=q.get('include_story', ['0'])[0] == '1',
                    include_tools=q.get('include_tools', ['0'])[0] == '1',
                ))
            elif u.path == '/api/ide/symbol':
                self.send_json(api_ide_symbol(q.get('name', [''])[0]))
            elif u.path == '/api/ide/symbols':
                self.send_json(api_ide_symbols())
            else:
                self.send_json(dict(error='not found'), 404)
        except Exception as e:
            self.send_json(dict(error=str(e), trace=traceback.format_exc()[-1500:]), 500)

    def do_POST(self):
        # 自定义请求头挡掉其他网页发来的跨站请求
        if not self.host_ok() or self.headers.get('X-JAF-Editor') != '1':
            return self.send_json(dict(error='forbidden'), 403)
        u = urlparse(self.path)
        n = int(self.headers.get('Content-Length') or 0)
        try:
            body = json.loads(self.rfile.read(n).decode('utf-8') or '{}')
            # 只读 IDE 智能接口不阻塞构建锁，保证补全/悬停/跳转毫秒级响应
            ide_handlers = {
                '/api/ide/complete': api_ide_complete,
                '/api/ide/hover': api_ide_hover,
                '/api/ide/definition': api_ide_definition,
                '/api/ide/signature': api_ide_signature,
            }
            ih = ide_handlers.get(u.path)
            if ih:
                return self.send_json(ih(body))
            handlers = {'/api/check': api_check, '/api/check_all': api_check_all,
                        '/api/build': api_build, '/api/deploy': api_deploy,
                        '/api/save': api_save, '/api/revert': api_revert, '/api/refresh': api_refresh,
                        '/api/writeback': api_writeback, '/api/verify': api_verify,
                        '/api/zone_override': api_zone_override}
            h = handlers.get(u.path)
            if not h:
                return self.send_json(dict(error='not found'), 404)
            with LOCK:
                self.send_json(h(body))
        except Exception as e:
            self.send_json(dict(ok=False, output='内部错误：%s\n%s' % (e, traceback.format_exc()[-1500:])), 200)


def main():
    port = int(sys.argv[1]) if len(sys.argv) > 1 else 8790
    srv = ThreadingHTTPServer(('127.0.0.1', port), Handler)
    print('JAF 编辑器： http://127.0.0.1:%d/' % port, flush=True)

    def warm():
        try:
            INDEX.load()
            ensure_symbols()
            INDEX.load_lower()
            if os.path.exists(OUT_JAM):
                INDEX.load_jam()
        except Exception:
            pass
    threading.Thread(target=warm, daemon=True).start()
    try:
        srv.serve_forever()
    except KeyboardInterrupt:
        pass


if __name__ == '__main__':
    main()
