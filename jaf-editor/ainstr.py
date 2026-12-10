# -*- coding: utf-8 -*-
"""AIN 字符串层工具：解析 AIN（v12）里的全部字符串，按字符映射后重新写回。

用途：汉化版 Rance10.ain 的字符串是 GBK，sys4dc/sys4c 只认 Shift_JIS。
这里把每个非 ASCII 字符一一映射到 JIS 第一/第二水准汉字（双字节，长度不变），
得到一份"合法 SJIS"的 AIN 给反编译器；反编译出的 UTF-8 源码再按映射表换回中文。

  python ainstr.py info  in.ain
  python ainstr.py remap in.ain out.ain map.json      # GBK -> 替身 SJIS
  python ainstr.py back  in.ain out.ain map.json      # 替身 SJIS -> GBK
  python ainstr.py text  map.json fwd|rev src_dir dst_dir   # 源码目录按映射表转换
"""
import sys, struct, zlib, json, os

NO_INITVAL = {13, 63, 79, 18, 19, 20, 21, 22, 23, 24, 25, 31, 32, 51, 52, 59, 60, 67, 69, 80}


class Reader:
    def __init__(self, buf):
        self.buf = buf
        self.i = 0
        self.tok = []      # [kind, bytes]  kind: None=raw, 'name','str','msg','msg1','fnam'
        self.raw_start = 0

    def flush(self):
        if self.i > self.raw_start:
            self.tok.append([None, self.buf[self.raw_start:self.i]])
        self.raw_start = self.i

    def i32(self):
        v = struct.unpack_from('<i', self.buf, self.i)[0]
        self.i += 4
        return v

    def s(self, kind):
        self.flush()
        e = self.buf.index(b'\0', self.i)
        self.tok.append([kind, self.buf[self.i:e]])
        self.i = e + 1
        self.raw_start = self.i

    def mark(self, kind):
        """把接下来的 4 字节 int 单独成 token（之后可回填）。"""
        self.flush()
        self.tok.append([kind, self.buf[self.i:self.i + 4]])
        self.i += 4
        self.raw_start = self.i
        return len(self.tok) - 1


def rd_type(r):
    data = r.i32(); r.i32(); rank = r.i32()
    if rank:
        rd_type(r)
    return data


def rd_vars(r, n, initval=True):
    for _ in range(n):
        r.s('name'); r.s('name')
        t = rd_type(r)
        if initval:
            if r.i32():
                if t == 12:
                    r.s('str')
                elif t in NO_INITVAL:
                    pass
                else:
                    r.i32()


def rd_functypes(r, n):
    for _ in range(n):
        r.s('name')
        rd_type(r)
        r.i32()
        nv = r.i32()
        rd_vars(r, nv)


def parse(buf):
    r = Reader(buf)
    info = {}
    sizefix = []   # (token index of size field, token index where counted region starts, tag)
    n = len(buf)
    while r.i + 4 < n:
        tag = buf[r.i:r.i + 4].decode('latin1')
        start = r.i
        r.i += 4
        if tag in ('VERS', 'KEYC', 'MAIN', 'MSGF', 'GVER', 'OJMP'):
            info[tag] = r.i32()
        elif tag == 'CODE':
            size = r.i32(); r.i += size; info[tag] = size
        elif tag == 'FUNC':
            cnt = r.i32(); info[tag] = cnt
            for _ in range(cnt):
                r.i32()
                r.s('name')
                rd_type(r)
                r.i32(); nv = r.i32(); r.i32(); r.i32()
                rd_vars(r, nv)
        elif tag == 'GLOB':
            cnt = r.i32(); info[tag] = cnt
            for _ in range(cnt):
                r.s('name'); r.s('name'); rd_type(r); r.i32()
        elif tag == 'GSET':
            cnt = r.i32(); info[tag] = cnt
            for _ in range(cnt):
                r.i32(); t = r.i32()
                if t == 12:
                    r.s('str')
                else:
                    r.i32()
        elif tag == 'STRT':
            cnt = r.i32(); info[tag] = cnt
            for _ in range(cnt):
                r.s('name')
                ni = r.i32()
                for _ in range(ni):
                    r.i32(); r.i32()
                r.i32(); r.i32(); nm = r.i32()
                rd_vars(r, nm)
        elif tag == 'MSG0':
            cnt = r.i32(); info[tag] = cnt
            for _ in range(cnt):
                r.s('msg')
        elif tag == 'MSG1':
            cnt = r.i32(); r.i32(); info[tag] = cnt
            for _ in range(cnt):
                ln = r.i32()
                r.i -= 4
                r.flush()
                raw = buf[r.i + 4:r.i + 4 + ln]
                dec = bytes(((b - k - 0x60) & 0xFF) for k, b in enumerate(raw))
                r.tok.append(['msg1', dec])
                r.i += 4 + ln
                r.raw_start = r.i
        elif tag == 'HLL0':
            cnt = r.i32(); info[tag] = cnt
            for _ in range(cnt):
                r.s('name')
                nf = r.i32()
                for _ in range(nf):
                    r.s('name'); r.i32(); na = r.i32()
                    for _ in range(na):
                        r.s('name'); r.i32()
        elif tag == 'SWI0':
            cnt = r.i32(); info[tag] = cnt
            for _ in range(cnt):
                r.i32(); r.i32(); nc = r.i32(); r.i += 8 * nc
        elif tag == 'SLBL':
            cnt = r.i32(); info[tag] = cnt
            for _ in range(cnt):
                r.s('name'); r.i32()
        elif tag == 'STR0':
            cnt = r.i32(); info[tag] = cnt
            for _ in range(cnt):
                r.s('str')
        elif tag == 'FNAM':
            cnt = r.i32(); info[tag] = cnt
            for _ in range(cnt):
                r.s('fnam')
        elif tag in ('FNCT', 'DELG'):
            k = r.mark('size')
            size = struct.unpack('<i', r.tok[k][1])[0]
            body = r.i
            cnt = r.i32(); info[tag] = cnt
            rd_functypes(r, cnt)
            r.flush()
            end_k = len(r.tok)
            info[tag + '_size'] = (size, r.i - body)
            sizefix.append((k, end_k, size - (r.i - body)))
        elif tag in ('OBJG', 'ENUM'):
            cnt = r.i32(); info[tag] = cnt
            for _ in range(cnt):
                r.s('name')
        else:
            raise SystemExit('unknown tag %r at %d' % (tag, start))
        info.setdefault('order', []).append(tag)
    r.i = n
    r.flush()
    return r.tok, info, sizefix


def serialize(tok, sizefix):
    # 回填 FNCT/DELG 的 size：size 字段之后到该段末尾的字节数 + 原偏差
    out = []
    pos = 0
    offs = []
    for kind, b in tok:
        offs.append(pos)
        if kind is None or kind == 'size':
            out.append(b); pos += len(b)
        elif kind == 'msg1':
            enc = bytes(((c + k + 0x60) & 0xFF) for k, c in enumerate(b))
            out.append(struct.pack('<i', len(b)) + enc); pos += 4 + len(b)
        else:
            out.append(b + b'\0'); pos += len(b) + 1
    offs.append(pos)
    for item in sizefix:
        if len(item) == 3:
            k, end_k, delta = item
            out[k] = struct.pack('<i', (offs[end_k] - offs[k + 1]) + delta)
    return b''.join(out)


def load(path):
    d = open(path, 'rb').read()
    if d[:8] != b'AI2\0\0\0\0\0':
        raise SystemExit('not an AI2 ain')
    out_len, in_len = struct.unpack_from('<ii', d, 8)
    buf = zlib.decompress(d[16:16 + in_len])
    assert len(buf) == out_len
    return buf


def save(path, buf):
    c = zlib.compress(buf, 9)
    open(path, 'wb').write(b'AI2\0\0\0\0\0' + struct.pack('<ii', len(buf), len(c)) + c)


def kanji_pool():
    pool = []
    for lead in list(range(0x88, 0xA0)) + list(range(0xE0, 0xEB)):
        for trail in list(range(0x40, 0x7F)) + list(range(0x80, 0xFD)):
            b = bytes([lead, trail])
            try:
                ch = b.decode('cp932')
            except UnicodeDecodeError:
                continue
            if len(ch) == 1 and 0x4E00 <= ord(ch) <= 0x9FFF and ch.encode('cp932') == b:
                try:
                    if ch.encode('shift_jis') != b:
                        continue
                except UnicodeEncodeError:
                    continue
                pool.append(ch)
    return pool


def cmd_info(path):
    buf = load(path)
    tok, info, sizefix = parse(buf)
    assert serialize(tok, sizefix) == buf, 'roundtrip mismatch'
    print('decompressed', len(buf), 'roundtrip OK')
    for k, v in info.items():
        print(' ', k, v)
    chars = set()
    bad = {}
    for kind, b in tok:
        if kind in (None, 'size'):
            continue
        try:
            s = b.decode('gbk')
        except UnicodeDecodeError:
            bad.setdefault(kind, []).append(b)
            continue
        chars.update(c for c in s if ord(c) > 0x7F)
    print('strings:', sum(1 for k, _ in tok if k not in (None, 'size')))
    print('distinct non-ascii chars:', len(chars))
    print('pool size:', len(kanji_pool()))
    for k, v in bad.items():
        print('undecodable (gbk)', k, len(v))
        for b in v[:8]:
            print('    ', b[:60], '| gb18030:', b.decode('gb18030', 'replace')[:40].encode('unicode_escape').decode())


def decode_src(b):
    """GBK 解码；解不了的字节用私用区字符 U+E000+byte 占位（可逆）。"""
    try:
        return b.decode('gbk')
    except UnicodeDecodeError:
        pass
    out = []
    i = 0
    while i < len(b):
        c = b[i]
        if c < 0x80:
            out.append(chr(c)); i += 1
            continue
        try:
            out.append(b[i:i + 2].decode('gbk')); i += 2
        except UnicodeDecodeError:
            out.append(chr(0xE000 + c)); i += 1
    return ''.join(out)


def encode_src(s):
    out = bytearray()
    for ch in s:
        o = ord(ch)
        if 0xE000 <= o <= 0xE0FF:
            out.append(o - 0xE000)
        else:
            out += ch.encode('gbk')
    return bytes(out)


def cmd_remap(src, dst, mapfile):
    buf = load(src)
    tok, info, sizefix = parse(buf)
    strs = [(i, decode_src(b)) for i, (k, b) in enumerate(tok) if k not in (None, 'size')]
    chars = sorted({c for _, s in strs for c in s if ord(c) > 0x7F})
    pool = kanji_pool()
    if len(chars) > len(pool):
        raise SystemExit('not enough substitute kanji: %d > %d' % (len(chars), len(pool)))
    # 本身就在池里的字映射到自己，其余按顺序占用剩下的池
    poolset = set(pool)
    fwd = {c: c for c in chars if c in poolset}
    free = [p for p in pool if p not in fwd]
    it = iter(free)
    for c in chars:
        if c not in fwd:
            fwd[c] = next(it)
    assert len(set(fwd.values())) == len(fwd)
    for i, s in strs:
        tok[i][1] = ''.join(fwd.get(c, c) for c in s).encode('cp932')
    out = serialize(tok, sizefix)
    save(dst, out)
    json.dump(fwd, open(mapfile, 'w', encoding='utf-8'), ensure_ascii=False, indent=0)
    print('chars', len(chars), 'identity', sum(1 for k, v in fwd.items() if k == v),
          'substituted', sum(1 for k, v in fwd.items() if k != v), 'size', len(buf), '->', len(out))


def cmd_back(src, dst, mapfile):
    fwd = json.load(open(mapfile, encoding='utf-8'))
    rev = {v: k for k, v in fwd.items()}
    buf = load(src)
    tok, info, sizefix = parse(buf)
    miss = set()
    for t in tok:
        if t[0] in (None, 'size'):
            continue
        s = t[1].decode('cp932')
        for c in s:
            if ord(c) > 0x7F and c not in rev:
                miss.add(c)
        t[1] = encode_src(''.join(rev.get(c, c) for c in s))
    if miss:
        print('WARNING: chars not in map (kept as-is):', ''.join(sorted(miss))[:200])
    out = serialize(tok, sizefix)
    save(dst, out)
    print('size', len(buf), '->', len(out))


def cmd_text(mapfile, direction, src, dst):
    fwd = json.load(open(mapfile, encoding='utf-8'))
    table = fwd if direction == 'fwd' else {v: k for k, v in fwd.items()}
    tr = {ord(k): v for k, v in table.items()}
    n = 0
    for root, dirs, files in os.walk(src):
        rel = os.path.relpath(root, src)
        rel_t = rel.translate(tr)
        os.makedirs(os.path.join(dst, rel_t), exist_ok=True)
        for f in files:
            p = os.path.join(root, f)
            data = open(p, 'rb').read()
            try:
                txt = data.decode('utf-8')
            except UnicodeDecodeError:
                open(os.path.join(dst, rel_t, f.translate(tr)), 'wb').write(data)
                continue
            open(os.path.join(dst, rel_t, f.translate(tr)), 'wb').write(txt.translate(tr).encode('utf-8'))
            n += 1
    print('files', n)


if __name__ == '__main__':
    a = sys.argv[1:]
    if a[0] == 'info':
        cmd_info(a[1])
    elif a[0] == 'remap':
        cmd_remap(a[1], a[2], a[3])
    elif a[0] == 'back':
        cmd_back(a[1], a[2], a[3])
    elif a[0] == 'text':
        cmd_text(a[1], a[2], a[3], a[4])
