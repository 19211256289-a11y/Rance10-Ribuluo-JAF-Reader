# -*- coding: utf-8 -*-
"""兰斯10 JAF 编辑器（本地网页）。

  python server.py [端口]          默认 8790，只监听 127.0.0.1

工作方式：
  - 「干净基底」= 常规流程（out.jam → alice）产出的 Rance10.ain。编辑器每次都在它上面
    重新应用 patches\\*.jaf，所以反复构建不会让文件越长越大。
  - 根目录 AIN 如果被常规流程更新过（哈希既不是上次部署的、也不是当前基底），
    就把它当作新的干净基底。
  - 工程（work\\src_sj）是干净基底的反编译结果，只用来提供声明和原始源码。
"""
import sys, os, re, json, time, shutil, struct, zlib, hashlib, subprocess, threading, traceback
from http.server import ThreadingHTTPServer, BaseHTTPRequestHandler
from urllib.parse import urlparse, parse_qs

ED = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(ED)
sys.path.insert(0, ED)
import ainstr
import jam_normalize

WORK = os.path.join(ED, 'work')
BIN = os.path.join(ED, 'bin')
PATCHES = os.path.join(ED, 'patches')
BUILD = os.path.join(ED, 'build')
BACKUP = os.path.join(ED, 'backup')
VENDOR = os.path.join(ED, 'vendor')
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

def sha256(path):
    h = hashlib.sha256()
    with open(path, 'rb') as f:
        for chunk in iter(lambda: f.read(1 << 20), b''):
            h.update(chunk)
    return h.hexdigest()


def load_state():
    try:
        return json.load(open(STATE, encoding='utf-8'))
    except Exception:
        return {}


def save_state(st):
    json.dump(st, open(STATE, 'w', encoding='utf-8'), ensure_ascii=False, indent=1)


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

def sync_clean(st):
    """确定干净基底。根目录 AIN 被别的流程更新过时，以它为新基底。"""
    root_sha = sha256(GAME_AIN)
    changed = False
    if not os.path.exists(CLEAN) or not st.get('clean_sha'):
        shutil.copyfile(GAME_AIN, CLEAN)
        st['clean_sha'] = root_sha
        changed = True
    elif root_sha != st.get('deployed_sha') and root_sha != st['clean_sha']:
        shutil.copyfile(GAME_AIN, CLEAN)
        st['clean_sha'] = root_sha
        changed = True
    st['root_sha'] = root_sha
    if changed:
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
    """把工程里每个函数原样重新编译，和基底 AIN 里的代码逐条比对。
    结果写入 work\\roundtrip.json：不在 unverified 里的函数，重编译结果与原版等价。"""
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
                    env_extra={'SYS4C_COMPARE': '1', 'SYS4C_VERIFY_REPORT': '1'})
    out = from_sj(out, fwd)
    unverified, summary = {}, None
    for line in out.split('\n'):
        p = line.rstrip('\r').split('\t')
        if p[0] == 'DIFF' and len(p) >= 3:
            unverified.setdefault(p[1], 'diff')
        elif p[0] == 'FAIL' and len(p) >= 3:
            unverified[p[1]] = 'fail: ' + re.sub(r'\s+Called from.*$', '', p[2])[:200]
        elif p[0] == 'SUMMARY':
            kv = dict(x.split('=', 1) for x in p[1:] if '=' in x)
            summary = dict(ok=int(kv.get('match', 0)) + int(kv.get('equiv', 0)) + int(kv.get('release', 0)),
                           exact=int(kv.get('match', 0)), diff=int(kv.get('diff', 0)), fail=int(kv.get('fail', 0)))
    if summary is None:
        raise RuntimeError('比对没有输出结果：' + out[-300:])
    rt = dict(time=time.strftime('%Y-%m-%d %H:%M:%S'), summary=summary, unverified=unverified)
    json.dump(rt, open(ROUNDTRIP, 'w', encoding='utf-8'), ensure_ascii=False)
    try:
        os.remove(tmp)
    except OSError:
        pass
    return rt


def load_roundtrip():
    try:
        return json.load(open(ROUNDTRIP, encoding='utf-8'))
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
            self.version = time.time()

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
        # 同名（重载/成对的访问器）编号
        seen = {}
        for k, f in enumerate(funcs):
            f['id'] = k
            key = f['name']
            f['ord'] = seen.get(key, 0)
            seen[key] = f['ord'] + 1
        for f in funcs:
            f['dup'] = seen[f['name']] > 1
        # 往返验证：None=没有数据或没有函数体，'ok'=原样重编译后与原版等价，
        # 'diff'=不一致，'fail: ...'=含编译器暂不支持的写法
        rt = load_roundtrip()
        un = rt['unverified'] if rt else {}
        for f in funcs:
            if f['stub'] or not rt:
                f['rt'] = None
                continue
            f['rt'] = 'ok'
            for cand in mangled_names(f):
                if cand in un:
                    f['rt'] = un[cand]
                    break
        self.files = files
        self.funcs = funcs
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


INDEX = Index()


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

def slug(f):
    s = re.sub(r'[^0-9A-Za-z_一-鿿぀-ヿ＀-￯]+', '_', f['name']).strip('_')
    if f['ord']:
        s += '__%d' % f['ord']
    return s[:120]


def patch_path(f):
    return os.path.join(PATCHES, slug(f) + '.jaf')


HEADER = '// jaf-editor: '
# 第二行：保存时只改了注释的补丁（注释补丁）。构建时不编译；原函数变了就标为过期。
KIND_MARK = '// jaf-editor-kind: comments'
# 第二行：新函数补丁（2026-11-25 加）。文件名 new__<名字>.jaf，内容是工程里没有的函数/方法，
# 构建时和普通补丁一样编译；在函数列表里排在反编译出的函数后面（id = 函数数 + 序号）。
NEW_MARK = '// jaf-editor-kind: new'
NEW_PREFIX = 'new__'


def read_patch(path):
    text = open(path, encoding='utf-8').read()
    name = ''
    if text.startswith(HEADER):
        first, _, text = text.partition('\n')
        name = first[len(HEADER):].strip()
    for mark in (KIND_MARK, NEW_MARK):
        if text.startswith(mark + '\n'):
            text = text[len(mark) + 1:]
            break
    return name, text


def patch_second_line(path):
    with open(path, encoding='utf-8') as fh:
        fh.readline()
        return fh.readline().rstrip('\n')


def patch_marked_comments(path):
    return patch_second_line(path) == KIND_MARK


def patch_marked_new(path):
    return patch_second_line(path) == NEW_MARK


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


def patch_target(fn):
    """补丁文件名对应的函数（没有就是 None，例如新函数）。"""
    INDEX.load()
    if getattr(INDEX, '_pmap_of', None) is not INDEX.funcs:
        INDEX._pmap = {slug(f) + '.jaf': f for f in INDEX.funcs}
        INDEX._pmap_of = INDEX.funcs
    return INDEX._pmap.get(fn)


def patch_kind(fn, text):
    """'comment'：保存时只改了注释（文件第二行有 KIND_MARK），现在代码仍与原始源码相同；
    'stale'：保存时是注释补丁，但原函数后来变了；'code'：普通补丁。
    没有标记的补丁一律按普通补丁编译——即使代码与原始源码相同（例如 2026-11-23 那 6 个
    “原样重编译”的补丁，部署的就是重编译后的版本）。'new'：新函数补丁（第二行 NEW_MARK）。"""
    path = os.path.join(PATCHES, fn)
    second = patch_second_line(path)
    if second == NEW_MARK:
        return 'new'
    if second != KIND_MARK:
        return 'code'
    f = patch_target(fn)
    # 每次列补丁都要判断；结果按（补丁文件、工程）缓存
    try:
        st = os.stat(path)
        key = (fn, st.st_mtime_ns, st.st_size, id(INDEX.funcs))
    except OSError:
        key = None
    if key is not None and key in KIND_CACHE:
        return KIND_CACHE[key]
    kind = 'comment' if (f is not None and not f.get('stub')
                         and code_key(text) == code_key(INDEX.source(f))) else 'stale'
    if key is not None:
        if len(KIND_CACHE) > 500:
            KIND_CACHE.clear()
        KIND_CACHE[key] = kind
    return kind


KIND_CACHE = {}


def list_patches():
    res = []
    for fn in sorted(os.listdir(PATCHES)):
        if fn.endswith('.jaf'):
            name, text = read_patch(os.path.join(PATCHES, fn))
            res.append(dict(file=fn, name=name or fn[:-4], text=text, kind=patch_kind(fn, text)))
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


def defined_functions(src):
    """源码里顶层定义的函数（类外定义的方法写作 类::方法），按出现顺序。"""
    names = []
    depth = 0
    lines = strip_code_noise(src).split('\n')
    for k, line in enumerate(lines):
        s = line.strip()
        if depth == 0 and s and '(' in s and not s.endswith(';') and \
                not re.match(r'(class|struct|interface|const|enum|functype|delegate)\b', s):
            # 定义：签名后面（同一行或下一行）是 {
            rest = s.rstrip('{').rstrip()
            nxt = next((l.strip() for l in lines[k + 1:] if l.strip()), '')
            if s.endswith('{') or nxt.startswith('{'):
                fn = func_name(rest)
                if fn and fn not in names:
                    names.append(fn)
        depth += line.count('{') - line.count('}')
        depth = max(depth, 0)
    return names


def check_new_source(src, own_file=None):
    """新函数补丁的检查：返回 (函数名列表, 错误文字或 '')。"""
    names = defined_functions(src)
    if not names:
        return names, '没有找到函数定义。新函数补丁里要写完整的函数，例如：\nint RMyFunc(int x)\n{\n\treturn x;\n}'
    INDEX.load()
    existing = {f['name'] for f in INDEX.funcs}
    errs = []
    for n in names:
        if n in existing:
            errs.append('「%s」是工程里已有的函数：请在左侧打开它直接修改，新函数补丁里只放新函数。' % n)
    for e in new_entries():
        if e['file'] == own_file:
            continue
        dup = set(names) & set(defined_functions(e['text']))
        for n in sorted(dup):
            errs.append('「%s」已经在另一个新函数补丁 patches\\%s 里定义了。' % (n, e['file']))
    return names, '\n'.join(errs)


def new_file_name(name):
    base = NEW_PREFIX + re.sub(r'[^0-9A-Za-z_一-鿿぀-ヿ＀-￯]+', '_', name).strip('_')[:100]
    fn, k = base + '.jaf', 2
    while os.path.exists(os.path.join(PATCHES, fn)):
        fn, k = '%s_%d.jaf' % (base, k), k + 1
    return fn


COMMENT_NOTE = '只改了注释：构建和部署时不会重新编译这个函数，游戏里的代码保持原样。'
STALE_NOTE = ('这个注释补丁已过期：原函数的代码后来变了（常规 out.jam 流程改过它），'
              '补丁里的代码已经不是现在的版本。构建时不会应用它；请对照原始源码重新加注释，或者「还原」。')


def patch_digest(patches):
    h = hashlib.sha256()
    for p in sorted(patches, key=lambda p: p['file']):
        h.update(p['file'].encode('utf-8') + b'\0' + p['text'].encode('utf-8') + b'\0')
    return h.hexdigest()


def find_func(name, ordinal=0):
    INDEX.load()
    for f in INDEX.funcs:
        if f['name'] == name and f['ord'] == ordinal:
            return f
    return None


# ----------------------------------------------------------------- 编译

def run_patch(sources, out_path):
    """sources: [(显示名, 源码文本)]。返回 (ok, 输出文本)。"""
    st = load_state()
    fwd = load_map()
    sync_clean(st)
    ensure_base_sj(st, fwd)
    pdir = os.path.join(WORK, 'patch_sj')
    shutil.rmtree(pdir, ignore_errors=True)
    os.makedirs(pdir)
    cmd = [SYS4C, 'patch', PJE, '--keep-crc', '--base-ain', BASE_SJ, '-o', out_path]
    names = {}
    for k, (name, text) in enumerate(sources):
        fn = os.path.join(pdir, 'p%03d.jaf' % k)
        open(fn, 'w', encoding='utf-8', newline='\n').write(to_sj(text.replace('\r\n', '\n'), fwd))
        names[os.path.basename(fn)] = name
        cmd += ['--source', fn]
    if os.path.exists(out_path):
        os.remove(out_path)
    code, out = run(cmd, cwd=WORK)
    out = from_sj(out, load_map())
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
        own = os.path.basename(patch_path(f)) if f else None
        # 已有普通补丁（没有注释补丁标记）的函数照常编译：它部署的就是重编译后的版本
        has_code_patch = bool(f) and os.path.exists(patch_path(f)) and not patch_marked_comments(patch_path(f))
        if f and not f.get('stub') and not has_code_patch and code_key(src) == code_key(INDEX.source(f)):
            return dict(ok=True, comments_only=True,
                        output='代码与原始源码相同，只有注释变化，不需要编译。\n' + COMMENT_NOTE)
    all_patches = list_patches()
    # 预检 GBK 可编码性，避免检查通过但构建时回转 GBK 报错
    bad_gbk = sorted({ch for ch in src if ord(ch) > 0x7F and not _gbk_ok(ch)})
    if bad_gbk:
        return dict(ok=False, output='源码包含无法用 GBK 编码的字符（构建回写 AIN 会失败）：' + ''.join(bad_gbk[:30]))
    # 新函数补丁总是一起编译：被检查的代码可能调用里面的函数
    news = [(p['name'], p['text']) for p in all_patches if p['kind'] == 'new' and p['file'] != own]
    others = [(p['name'], p['text']) for p in all_patches if p['kind'] == 'code' and p['file'] != own]
    with_others = bool(body.get('with_patches'))
    sources = news + (others if with_others else []) + [(name, src)]
    ok, out = run_patch(sources, os.path.join(WORK, 'check.sj.ain'))
    out = out or ('编译通过' if ok else '编译失败（没有输出）')
    if ok and f and f.get('rt') == 'diff':
        out += '\n' + RT_WARN['diff']
    return dict(ok=ok, output=out)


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
    all_patches = list_patches()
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
        sync_clean(st)
        shutil.copyfile(CLEAN, out_gbk)
        msg = '没有需要编译的补丁，构建结果就是干净基底。'
    else:
        ok, out = run_patch([(p['name'], p['text']) for p in patches], out_sj)
        if not ok:
            return dict(ok=False, output=out)
        back_ain(out_sj, out_gbk, load_map())
        a = ainstr.load(CLEAN)
        b = ainstr.load(out_gbk)
        ca = struct.unpack_from('<i', a, 12)[0]
        cb = struct.unpack_from('<i', b, 12)[0]
        same = a[16:16 + ca] == b[16:16 + ca]
        msg = '%s\n应用了 %d 个补丁：%s\n代码段 %d → %d 字节（+%d），原有代码%s。' % (
            out + '\n' if out else '', len(patches), '、'.join(p['name'] for p in patches),
            ca, cb, cb - ca, '未改动' if same else '发生了变化（异常，请不要部署）')
        if not same:
            return dict(ok=False, output=msg)
    st = load_state()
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
    out_gbk = os.path.join(BUILD, 'Rance10.ain')
    if not os.path.exists(out_gbk) or sha256(out_gbk) != st.get('build_sha'):
        return dict(ok=False, output='请先构建。')
    if st.get('build_digest') != patch_digest(list_patches()):
        return dict(ok=False, output='构建之后补丁有改动，请重新构建。')
    if game_running():
        return dict(ok=False, output='游戏正在运行，请先关闭游戏再部署。')
    root_sha = sha256(GAME_AIN)
    if root_sha not in (st.get('deployed_sha'), st.get('clean_sha')):
        return dict(ok=False, output='根目录的 Rance10.ain 在构建之后被其他流程改过，请重新构建。')
    ts = time.strftime('%Y%m%d-%H%M%S')
    bak = os.path.join(BACKUP, 'Rance10.%s.ain' % ts)
    shutil.copyfile(GAME_AIN, bak)
    tmp_dst = GAME_AIN + '.jaf_editor_tmp'
    shutil.copyfile(out_gbk, tmp_dst)
    os.replace(tmp_dst, GAME_AIN)
    st['deployed_sha'] = sha256(GAME_AIN)
    st['deployed_time'] = time.strftime('%Y-%m-%d %H:%M:%S')
    st['deployed_patches'] = st.get('build_patches', [])
    st['deployed_digest'] = st.get('build_digest')
    st['deployed_hashes'] = {p['name']: hashlib.sha256(p['text'].encode('utf-8')).hexdigest()
                             for p in list_patches() if p['kind'] in BUILT_KINDS}
    save_state(st)
    baks = sorted(f for f in os.listdir(BACKUP) if f.endswith('.ain'))
    for old in baks[:-10]:
        os.remove(os.path.join(BACKUP, old))
    return dict(ok=True, output='已部署到游戏目录。\n部署前的文件备份在 backup\\%s\nSHA256 %s' % (
        os.path.basename(bak), st['deployed_sha']))


def api_status(busy=False):
    st = load_state()
    if not busy:
        try:
            sync_clean(st)
        except Exception as e:
            st['error'] = str(e)
    INDEX.load()
    patches = list_patches()
    deployed = st.get('deployed_patches', [])
    root_is_clean = st.get('root_sha') == st.get('clean_sha')
    code_patches = [p for p in patches if p['kind'] in BUILT_KINDS]
    code_names = [p['name'] for p in code_patches]
    dep_hashes = {} if root_is_clean else st.get('deployed_hashes')
    if dep_hashes is not None:
        cur_hashes = {p['name']: hashlib.sha256(p['text'].encode('utf-8')).hexdigest() for p in code_patches}
        pending = sorted(n for n in (set(cur_hashes) | set(dep_hashes))
                         if cur_hashes.get(n) != dep_hashes.get(n))
    else:
        pending = sorted(set(code_names) ^ set([] if root_is_clean else deployed))
    return dict(
        functions=len(INDEX.funcs),
        stubs=sum(1 for f in INDEX.funcs if f['stub']),
        project_time=st.get('project_time'),
        stale=bool(st.get('project_sha')) and st.get('project_sha') != st.get('clean_sha'),
        no_project=not INDEX.funcs,
        patches=[dict(name=p['name'], file=p['file'], kind=p['kind']) for p in patches],
        deployed_patches=[] if root_is_clean else deployed,
        deployed_time=None if root_is_clean else st.get('deployed_time'),
        # 注释补丁不进 AIN，不算“未部署”
        pending=pending,
        build_time=st.get('build_time'),
        roundtrip=(load_roundtrip() or {}).get('summary'),
        busy=busy,
        read_only=READ_ONLY,
        version=INDEX.version,
        # 新函数补丁的列表变了，页面要重新取函数列表（它们排在函数列表末尾）
        new_sig='|'.join(p['file'] + ':' + p['name'] for p in patches if p['kind'] == 'new'),
    )


def api_search(q, mode):
    INDEX.load()
    q = q.strip()
    res = []
    ql = q.lower()
    kinds = {p['name']: p['kind'] for p in list_patches()}
    patched = set(kinds)
    if mode == 'text' and q:
        for f in INDEX.funcs:
            lines = INDEX.files[f['file']]
            for k in range(f['start'], f['end'] + 1):
                if q in lines[k]:
                    res.append(dict(id=f['id'], name=f['name'], ord=f['ord'], stub=f['stub'],
                                    patched=f['name'] in patched, kind=kinds.get(f['name']),
                                    hit=lines[k].strip()[:120], line=k - f['start']))
                    break
            if len(res) >= 200:
                break
    else:
        exact, prefix, rest = [], [], []
        for f in INDEX.funcs:
            n = f['name'].lower()
            if not ql:
                if f['name'] in patched:
                    exact.append(f)
                continue
            if ql not in n:
                continue
            tail = n.rsplit('::', 1)[-1]
            (exact if tail == ql or n == ql else prefix if tail.startswith(ql) else rest).append(f)
        for f in (exact + prefix + rest)[:200]:
            res.append(dict(id=f['id'], name=f['name'], ord=f['ord'], stub=f['stub'],
                            patched=f['name'] in patched, kind=kinds.get(f['name']), rt=f.get('rt')))
    return dict(results=res, total=len(res))


NEW_NOTE = ('新函数补丁：这里的函数是工程里原来没有的，构建时追加到 AIN 末尾。'
            '「还原」会删除这个补丁文件。')

NEW_TEMPLATE = '''\
// 新函数补丁：写工程里原来没有的函数（可以写好几个），保存后和其他补丁一起「构建」「部署」。
// 已有的函数不要写在这里，请在左侧打开它直接修改（可以调用这里的新函数）。
//
// 给已有的类加方法：先写一个只含方法声明的 class，再在类外定义方法，例如
//   class SceneBattle {
//   public:
//   	int RMyHook(int id);
//   };
//   int SceneBattle::RMyHook(int id) { return 0; }
//
// 新的全局变量暂不支持，状态请继续用 tt[] 等现有全局；常量可以写：const int TT_MY_FLAG = 8120;
// 按钮回调这类“函数指针”写 &RMyFunction。

int RMyFunction(int x)
{
	return x;
}
'''


def new_function_dict(ent):
    return dict(id=ent['id'], name=ent['name'], ord=0, dup=False, stub=False, file=ent['file'], line=1,
                original=None, source=ent['text'], patched=True, kind='new', is_new=True, rt=None,
                rt_note=NEW_NOTE)


def api_function(fid):
    INDEX.load()
    if fid in ('new', None):
        if READ_ONLY:
            return dict(error=READ_ONLY_MSG)
        return dict(id=None, name='新函数', ord=0, dup=False, stub=False, file=None, line=1, original=None,
                    source=NEW_TEMPLATE, patched=False, kind='new', is_new=True, rt=None, rt_note='')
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
    pp = patch_path(f)
    patched = os.path.exists(pp)
    source = read_patch(pp)[1] if patched else original
    kind = patch_kind(os.path.basename(pp), source) if patched else None
    note = {'comment': COMMENT_NOTE, 'stale': STALE_NOTE}.get(kind) or rt_note(f)
    return dict(id=f['id'], name=f['name'], ord=f['ord'], dup=f['dup'], stub=f['stub'], file=f['file'],
                line=f['start'] + 1, original=original if patched else None, source=source,
                patched=patched, kind=kind, rt=f.get('rt'), rt_note=note)


def api_index():
    """全部函数的精简列表（页面自己做函数名搜索和分类浏览）。
    每项 [名称, 标记]：s=无法反编译，o=往返验证通过，d=未通过，f=暂不支持编译，
    n=新函数补丁（排在最后，id = 反编译出的函数数 + 序号）。"""
    INDEX.load()
    res = []
    for f in INDEX.funcs:
        rt = f.get('rt')
        code = 's' if f['stub'] else 'o' if rt == 'ok' else 'd' if rt == 'diff' else 'f' if rt else ''
        res.append([f['name'], code])
    ents = new_entries()
    for e in ents:
        res.append([e['name'], 'n'])
    return dict(version=INDEX.version, funcs=res,
                new_sig='|'.join(e['file'] + ':' + e['name'] for e in ents))


def split_terms(q):
    """空格分开的多个词；"..." 里的空格算词的一部分。"""
    terms = [a or b for a, b in re.findall(r'"([^"]+)"|(\S+)', q)]
    return [t.lower() for t in terms if t]


def api_find(q, limit=150):
    """代码搜索：每个词都要在函数里出现（不区分大小写）。补丁过的函数搜补丁里的文本（含注释）。
    返回每个函数前几行命中的行（行号从函数第一行算起）。"""
    terms = split_terms(q)
    if not terms:
        return dict(results=[], total=0, truncated=False)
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
        res.append(dict(id=f['id'], name=f['name'], ord=f['ord'], count=count, hits=hits, name_hit=name_hit,
                        lines=len(lines)))

    for fname, text in INDEX.lower.items():
        funcs = INDEX.by_file.get(fname, [])
        file_ok = all(t in text for t in terms)
        for f in funcs:
            if f['id'] in patched:
                scan(f, patched[f['id']].split('\n'))
            elif file_ok and not f['stub']:
                lines = INDEX.files[fname][f['start']:f['end'] + 1]
                scan(f, lines)
    for e in new_entries(all_patches):
        scan(dict(e, ord=0), e['text'].split('\n'))
    # 名字也命中的排前面，其次按命中行数
    res.sort(key=lambda r: (not r['name_hit'], -r['count'], r['lines']))
    return dict(results=res[:limit], total=total, truncated=total > limit, terms=terms)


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
    if READ_ONLY:
        return dict(ok=False, output=READ_ONLY_MSG)
    src = body['source'].replace('\r\n', '\n').rstrip('\n') + '\n'
    ent = find_new_req(body)
    if (body.get('file') or body.get('id') is not None) and ent is None:
        return dict(ok=False, output='没有这个新函数补丁（可能已被删除），请重新新建。')
    names, err = check_new_source(src, ent['file'] if ent else None)
    if err:
        return dict(ok=False, output='没有保存：\n' + err)
    fn = ent['file'] if ent else new_file_name(names[0])
    open(os.path.join(PATCHES, fn), 'w', encoding='utf-8', newline='\n').write(
        HEADER + names[0] + '\n' + NEW_MARK + '\n' + src)
    new = next((e for e in new_entries() if e['file'] == fn), None)
    out = '已保存新函数补丁 patches\\%s（%d 个函数：%s）\n「构建」「部署」后进入游戏。' % (
        fn, len(names), '、'.join(names))
    return dict(ok=True, patched=True, kind='new', is_new=True, id=new['id'] if new else None,
                name=names[0], file=fn, output=out)


def api_save(body):
    INDEX.load()
    if is_new_request(body):
        return api_save_new(body)
    f = INDEX.funcs[int(body['id'])]
    src = body['source'].replace('\r\n', '\n').rstrip('\n') + '\n'
    if src.strip() == INDEX.source(f).strip():
        if os.path.exists(patch_path(f)):
            os.remove(patch_path(f))
        return dict(ok=True, patched=False, output='内容与原始源码相同，未保存补丁。')
    comments_only = not f.get('stub') and code_key(src) == code_key(INDEX.source(f))
    if READ_ONLY and not comments_only:
        return dict(ok=False, output='只读浏览模式下仅允许保存纯注释（不得改动代码逻辑）；如需放弃代码修改请点「还原」。')
    was_code = os.path.exists(patch_path(f)) and not patch_marked_comments(patch_path(f))
    open(patch_path(f), 'w', encoding='utf-8', newline='\n').write(
        HEADER + f['name'] + '\n' + (KIND_MARK + '\n' if comments_only else '') + src)
    if comments_only:
        out = '已保存为注释补丁 patches\\%s\n%s' % (os.path.basename(patch_path(f)), COMMENT_NOTE)
        if was_code and f['name'] in load_state().get('deployed_patches', []):
            out += ('\n注意：游戏里现在是这个函数重新编译后的版本；下次「构建」「部署」后会换回原版代码'
                    '（代码逻辑相同，只是不再重新编译）。')
        return dict(ok=True, patched=True, kind='comment', output=out)
    out = '已保存补丁 patches\\%s' % os.path.basename(patch_path(f))
    if f.get('rt') == 'diff':
        out += '\n' + RT_WARN['diff']
    return dict(ok=True, patched=True, kind='code', output=out)


def api_revert(body):
    INDEX.load()
    if is_new_request(body):
        ent = find_new_req(body)
        if ent is None:
            return dict(ok=True, output='这个新函数还没有保存，没有补丁文件。')
        path = os.path.join(PATCHES, ent['file'])
        bak = os.path.join(BACKUP, 'deleted-%s-%s' % (time.strftime('%Y%m%d-%H%M%S'), ent['file']))
        shutil.copyfile(path, bak)
        os.remove(path)
        return dict(ok=True, output='已删除新函数补丁 patches\\%s（副本在 backup\\%s）。' % (
            ent['file'], os.path.basename(bak)))
    f = INDEX.funcs[int(body['id'])]
    if os.path.exists(patch_path(f)):
        os.remove(patch_path(f))
    return dict(ok=True, output='已删除补丁，恢复为原始源码。')


def api_refresh(body):
    st = load_state()
    sync_clean(st)
    msgs = []
    refresh_project(st, msgs.append)
    INDEX.load()
    return dict(ok=True, output='\n'.join(msgs) + '\n工程已刷新：%d 个函数。' % len(INDEX.funcs))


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
                self.send_json(api_search(q.get('q', [''])[0], q.get('mode', ['name'])[0]))
            elif u.path == '/api/function':
                if 'id' not in q:
                    return self.send_json(dict(error='missing id'), 400)
                self.send_json(api_function(q['id'][0]))
            elif u.path == '/api/jam':
                if 'id' not in q:
                    return self.send_json(dict(error='missing id'), 400)
                self.send_json(api_jam(q['id'][0], 200000 if q.get('all') else 4000))
            elif u.path == '/api/index':
                self.send_json(api_index())
            elif u.path == '/api/find':
                self.send_json(api_find(q.get('q', [''])[0]))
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
            handlers = {'/api/check': api_check, '/api/build': api_build, '/api/deploy': api_deploy,
                        '/api/save': api_save, '/api/revert': api_revert, '/api/refresh': api_refresh}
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
