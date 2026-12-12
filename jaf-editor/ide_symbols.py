# -*- coding: utf-8 -*-
"""兰斯10 JAF 静态符号与类型推导引擎（100% 离线，纯 Python 标准库）。

从 work\\src_sj\\{classes.jaf, globals.jaf, constants.jaf, HLL\\*.hll} 与 INDEX.funcs 构建全库符号索引，
为前端提供类 VS Code 的智能体验：
  - complete()      : 上下文感知代码补全（支持 . / ?. / :: / 链式表达式 / 局部变量 / 关键字片段）
  - hover()         : 悬停类型、签名、重载列表、往返状态与定义位置
  - definition()    : 跳转到函数实现 / 类与枚举定义 / 局部变量声明
  - signature()     : 函数调用参数实时提示（高亮当前第 N 个参数 + 多重载）
  - symbol_detail() : 右侧「类型定义」面板（完整类/接口/枚举/全局/HLL 视图，方法可点击跳转实现）
"""
from __future__ import annotations

import os
import re
import threading
import time

# JAF 关键字与常用片段
JAF_KEYWORDS = [
    ('if', 'keyword', '条件分支', 'if (${1}) {\n\t\n}'),
    ('else', 'keyword', '否则分支', 'else {\n\t\n}'),
    ('for', 'keyword', '计数循环', 'for (int i = 0; i < ; ++i) {\n\t\n}'),
    ('while', 'keyword', '条件循环', 'while () {\n\t\n}'),
    ('do', 'keyword', '后测循环', 'do {\n\t\n} while ();'),
    ('foreach', 'keyword', '遍历容器', 'foreach (item : ) {\n\t\n}'),
    ('foreach_r', 'keyword', '逆序遍历容器', 'foreach_r (item : ) {\n\t\n}'),
    ('switch', 'keyword', '分支跳转', 'switch () {\ncase :\n\tbreak;\ndefault:\n\tbreak;\n}'),
    ('case', 'keyword', '分支项', 'case '),
    ('default', 'keyword', '默认分支', 'default:'),
    ('break', 'keyword', '跳出循环/switch', 'break;'),
    ('continue', 'keyword', '继续下一轮循环', 'continue;'),
    ('return', 'keyword', '返回', 'return '),
    ('goto', 'keyword', '跳转到标签', 'goto '),
    ('new', 'keyword', '构造对象', 'new '),
    ('this', 'keyword', '当前类实例', 'this'),
    ('NULL', 'keyword', '空引用', 'NULL'),
    ('true', 'keyword', '布尔真', 'true'),
    ('false', 'keyword', '布尔假', 'false'),
    ('ref', 'keyword', '引用修饰符', 'ref '),
    ('const', 'keyword', '常量修饰符', 'const '),
    ('array@', 'keyword', '数组类型', 'array@'),
    ('int', 'type', '32位有符号整数', 'int '),
    ('float', 'type', '32位浮点数', 'float '),
    ('bool', 'type', '布尔型', 'bool '),
    ('string', 'type', '字符串', 'string '),
    ('void', 'type', '无返回值', 'void '),
    ('lint', 'type', '长整型（注意：Rance10 VM 禁用）', 'lint '),
    ('class', 'keyword', '类声明', 'class '),
    ('struct', 'keyword', '结构体声明', 'struct '),
    ('enum', 'keyword', '枚举声明', 'enum '),
]

IDENT_CH_RX = re.compile(r'[0-9A-Za-z_\u0080-\uffff<>]')
WORD_CH_RX = re.compile(r'[0-9A-Za-z_\u0080-\uffff]')
TYPE_UNWRAP_RX = re.compile(r'^(?:const\s+|ref\s+)+')


def _strip_comments(text: str) -> str:
    """用空格替换注释，保留行数与列对齐。"""
    out = []
    i, n = 0, len(text)
    while i < n:
        c = text[i]
        if text.startswith('//', i):
            j = text.find('\n', i)
            end = n if j < 0 else j
            out.append(' ' * (end - i))
            i = end
        elif text.startswith('/*', i):
            j = text.find('*/', i + 2)
            end = n if j < 0 else j + 2
            out.append(re.sub(r'[^\n]', ' ', text[i:end]))
            i = end
        elif c in '"\'':
            j = i + 1
            while j < n and text[j] != c and text[j] != '\n':
                j += 2 if text[j] == '\\' and j + 1 < n and text[j + 1] != '\n' else 1
            end = min(j + 1 if j < n and text[j] == c else j, n)
            out.append(text[i:end])
            i = end
        else:
            out.append(c)
            i += 1
    return ''.join(out)


def _split_top_level(s: str, sep: str = ',') -> list[str]:
    parts, cur = [], []
    ad = pd = bd = 0
    in_str = None
    i, n = 0, len(s)
    while i < n:
        c = s[i]
        if in_str:
            cur.append(c)
            if c == '\\' and i + 1 < n:
                cur.append(s[i + 1])
                i += 2
                continue
            if c == in_str:
                in_str = None
        else:
            if c in '"\'':
                in_str = c
                cur.append(c)
            elif c == '<':
                ad += 1; cur.append(c)
            elif c == '>':
                ad = max(0, ad - 1); cur.append(c)
            elif c == '(':
                pd += 1; cur.append(c)
            elif c == ')':
                pd = max(0, pd - 1); cur.append(c)
            elif c == '[':
                bd += 1; cur.append(c)
            elif c == ']':
                bd = max(0, bd - 1); cur.append(c)
            elif c == sep and ad == 0 and pd == 0 and bd == 0:
                parts.append(''.join(cur).strip())
                cur = []
            else:
                cur.append(c)
        i += 1
    tail = ''.join(cur).strip()
    if tail:
        parts.append(tail)
    return parts


def _parse_sig(sig: str) -> tuple[str, str, list[tuple[str, str]], str]:
    """解析 'Ret Name(Type a, Type b)' -> (ret, name, [(type, pname), ...], params_raw)。"""
    s = sig.strip().rstrip(';').strip()
    rp = s.rfind(')')
    if rp < 0:
        return '', s, [], ''
    depth, lp = 0, -1
    for i in range(rp, -1, -1):
        if s[i] == ')':
            depth += 1
        elif s[i] == '(':
            depth -= 1
            if depth == 0:
                lp = i
                break
    if lp < 0:
        return '', s, [], ''
    head = s[:lp].strip()
    params_raw = s[lp + 1:rp].strip()
    # Split head into (ret, name) at last top-level space outside <...>
    ad = 0
    sp = -1
    for i in range(len(head) - 1, -1, -1):
        ch = head[i]
        if ch == '>':
            ad += 1
        elif ch == '<':
            ad = max(0, ad - 1)
        elif ch == ' ' and ad == 0:
            sp = i
            break
    if sp >= 0:
        ret = head[:sp].strip()
        name = head[sp + 1:].strip()
    else:
        ret = ''
        name = head
    params = []
    if params_raw and params_raw != 'void':
        for p in _split_top_level(params_raw, ','):
            p_clean = p.split('=', 1)[0].strip()
            m = re.match(r'^(.+?)\s+([A-Za-z_一-鿿぀-ヿ][0-9A-Za-z_一-鿿぀-ヿ]*)$', p_clean)
            if m:
                params.append((m.group(1).strip(), m.group(2).strip()))
            else:
                params.append((p_clean, ''))
    return ret, name, params, params_raw


def unwrap_type(ty: str) -> str:
    """去掉 ref / const / wrap<...> / option<...> 外壳，得到核心类型名。"""
    t = (ty or '').strip()
    while True:
        t2 = TYPE_UNWRAP_RX.sub('', t).strip()
        if t2.startswith('wrap<') and t2.endswith('>'):
            t2 = t2[5:-1].strip()
        elif t2.startswith('option<') and t2.endswith('>'):
            t2 = t2[7:-1].strip()
        if t2 == t:
            return t
        t = t2


def unwrap_array_elem(ty: str) -> str | None:
    """若 ty 是 array@T / array@T@2 / array<T> / ref array@T，返回元素类型 T。"""
    t = unwrap_type(ty)
    if t.startswith('array@'):
        inner = t[6:]
        # 多维数组 array@int@2 -> array@int
        m = re.match(r'^(.+)@(\d+)$', inner)
        if m:
            rank = int(m.group(2))
            if rank > 2:
                return 'array@%s@%d' % (m.group(1), rank - 1)
            return 'array@' + m.group(1)
        return inner.strip()
    if t.startswith('array<') and t.endswith('>'):
        return t[6:-1].strip()
    return None


def _fuzzy_score(query: str, label: str) -> int:
    """返回匹配分（越高越好，-1 表示不匹配）。"""
    if not query:
        return 100
    ql = query.lower()
    ll = label.lower()
    if ll == ql:
        return 1000
    if ll.startswith(ql):
        return 800 - min(len(label), 100)
    idx = ll.find(ql)
    if idx >= 0:
        # 优先匹配单词边界（:: / _ / 驼峰）
        bonus = 120 if idx > 0 and label[idx - 1] in ':_.' or label[idx].isupper() else 0
        return 500 + bonus - idx
    # 顺序子序列模糊匹配（VS Code 风格：gpc -> GetPlayerCard）
    qi = 0
    score = 200
    for i, ch in enumerate(ll):
        if ch == ql[qi]:
            if i == 0 or label[i - 1] in ':_.' or label[i].isupper():
                score += 18
            qi += 1
            if qi == len(ql):
                return score - len(label)
    return -1


class SymbolIndex:
    def __init__(self):
        self.lock = threading.RLock()
        self.version = None
        self.classes = {}       # name -> dict
        self.enums = {}         # name -> dict
        self.delegates = {}     # name -> dict
        self.globals = {}       # full_name -> dict
        self.globals_short = {} # short_name -> [full_name, ...]
        self.hlls = {}          # lib_name -> [dict, ...]
        self.ns_funcs = {}      # namespace -> [func_dict, ...]
        self.func_by_name = {}  # full_name -> [func_dict, ...]
        self.global_funcs = []  # top-level (no ::) funcs
        self.all_func_names = []
        self.build_ms = 0
        self._base_classes = {}
        self._base_enums = {}
        self._base_delegates = {}
        self._base_globals = {}
        self._base_globals_short = {}
        self._base_func_by_name = {}
        self._base_global_funcs = []
        self._patch_sig = None

    def invalidate(self):
        with self.lock:
            self.version = None
            self._patch_sig = None

    def ensure(self, src_dir, funcs, from_sj, fwd, new_patches=None):
        ver = (len(funcs), os.path.getmtime(src_dir) if os.path.isdir(src_dir) else 0)
        if self.version != ver:
            with self.lock:
                if self.version != ver:
                    self._build(src_dir, funcs, from_sj, fwd, ver)
        self._sync_new_patches(new_patches, len(funcs))

    def _build(self, src_dir, funcs, from_sj, fwd, ver):
        t0 = time.time()
        classes = {}
        enums = {}
        delegates = {}
        globs = {}
        globs_short = {}
        hlls = {}
        ns_funcs = {}
        func_by_name = {}
        global_funcs = []

        # 1. 索引全部 31k+ 反编译函数
        for f in funcs:
            name = f['name']
            ret, _, params, params_raw = _parse_sig(f['sig'])
            entry = dict(
                id=f['id'], name=name, sig=f['sig'], ret=ret,
                params=params, params_raw=params_raw,
                ord=f.get('ord', 0), sig_ord=f.get('sig_ord', 0),
                file=f['file'], line=f['start'] + 1,
                rt=f.get('rt'), stub=f.get('stub', False),
            )
            func_by_name.setdefault(name, []).append(entry)
            if '::' in name:
                # 若是属性访问器 A::B::get / A::B::set，归属类 A（而非 A::B）
                if name.endswith('::get') or name.endswith('::set'):
                    base = name.rsplit('::', 1)[0]
                    ns = base.rsplit('::', 1)[0] if '::' in base else ''
                else:
                    ns = name.rsplit('::', 1)[0]
                if ns:
                    ns_funcs.setdefault(ns, []).append(entry)
            else:
                global_funcs.append(entry)

        # 2. 解析 classes.jaf（class / interface / enum / delegate）
        cls_path = os.path.join(src_dir, 'classes.jaf')
        if os.path.exists(cls_path):
            text = from_sj(open(cls_path, encoding='utf-8').read(), fwd)
            lines = text.split('\n')
            i, n = 0, len(lines)
            while i < n:
                l = lines[i].strip()
                m_cls = re.match(r'^(class|interface|struct)\s+([^\s{]+)(?:\s+implements\s+([^{]+))?\s*\{$', l)
                if m_cls:
                    kind, cname, impl_raw = m_cls.group(1), m_cls.group(2), m_cls.group(3)
                    impls = [x.strip() for x in impl_raw.split(',')] if impl_raw else []
                    start_ln = i + 1
                    j = i + 1
                    members, methods = [], []
                    props = {}
                    access = 'public'
                    while j < n and lines[j].strip() != '};':
                        ml = lines[j].strip()
                        if ml in ('public:', 'private:'):
                            access = ml[:-1]
                        elif ml and not ml.startswith('//'):
                            if '(' in ml and ml.endswith(');'):
                                ret, mname, params, params_raw = _parse_sig(ml)
                                if mname.endswith('::get') or mname.endswith('::set'):
                                    pname, acc_kind = mname.rsplit('::', 1)
                                    pobj = props.setdefault(pname, dict(
                                        name=pname, type='', get_sig='', set_sig='',
                                        get_id=None, set_id=None, line=j + 1,
                                    ))
                                    full_acc = cname + '::' + mname
                                    f_hits = func_by_name.get(full_acc, [])
                                    if acc_kind == 'get':
                                        pobj['type'] = ret or pobj['type']
                                        pobj['get_sig'] = ml
                                        if f_hits:
                                            pobj['get_id'] = f_hits[0]['id']
                                    else:
                                        if not pobj['type'] and params:
                                            pobj['type'] = params[0][0]
                                        pobj['set_sig'] = ml
                                        if f_hits:
                                            pobj['set_id'] = f_hits[0]['id']
                                else:
                                    full_m = cname + '::' + mname
                                    f_hits = func_by_name.get(full_m, [])
                                    # 匹配最接近参数个数的 func_id
                                    fid = None
                                    for fh in f_hits:
                                        if len(fh['params']) == len(params):
                                            fid = fh['id']
                                            break
                                    if fid is None and f_hits:
                                        fid = f_hits[0]['id']
                                    methods.append(dict(
                                        name=mname, ret=ret, params=params,
                                        params_raw=params_raw, sig=ml.rstrip(';'),
                                        access=access, line=j + 1, func_id=fid,
                                    ))
                            elif ml.endswith(';'):
                                decl = ml[:-1].split('=', 1)[0].strip()
                                # 匹配成员名（支持 <Rate> 自动属性背书字段、数组后缀 [N]）
                                decl_no_arr = re.sub(r'\[[^\]]*\]$', '', decl).strip()
                                mm = re.match(r'^(.+?)\s+(<[^>]+>|[A-Za-z_一-鿿぀-ヿ][0-9A-Za-z_一-鿿぀-ヿ]*)$', decl_no_arr)
                                if mm:
                                    mtype, mname = mm.group(1).strip(), mm.group(2).strip()
                                    members.append(dict(
                                        name=mname, type=mtype, raw=ml,
                                        access=access, line=j + 1,
                                    ))
                        j += 1
                    end_ln = min(j + 1, n)
                    classes[cname] = dict(
                        name=cname, kind=kind, implements=impls,
                        members=members, props=props, methods=methods,
                        start_line=start_ln, end_line=end_ln,
                        raw='\n'.join(lines[i:end_ln]),
                    )
                    i = j + 1
                    continue

                m_enum = re.match(r'^enum\s+([^\s{]+)\s*\{$', l)
                if m_enum:
                    ename = m_enum.group(1)
                    start_ln = i + 1
                    j = i + 1
                    vals = []
                    while j < n and lines[j].strip() != '};':
                        el = lines[j].strip().rstrip(',').strip()
                        if el and not el.startswith('//'):
                            if '=' in el:
                                vn, vv = el.split('=', 1)
                                vals.append(dict(name=vn.strip(), val=vv.strip(), raw=el, line=j + 1))
                            else:
                                vals.append(dict(name=el, val='', raw=el, line=j + 1))
                        j += 1
                    end_ln = min(j + 1, n)
                    enums[ename] = dict(
                        name=ename, kind='enum', values=vals,
                        start_line=start_ln, end_line=end_ln,
                        raw='\n'.join(lines[i:end_ln]),
                    )
                    i = j + 1
                    continue

                m_dg = re.match(r'^delegate\s+(.+?)\s+([^\s(]+)\s*\(([^)]*)\)\s*;$', l)
                if m_dg:
                    dret, dname, dparams = m_dg.group(1).strip(), m_dg.group(2).strip(), m_dg.group(3).strip()
                    delegates[dname] = dict(name=dname, kind='delegate', ret=dret, params_raw=dparams, raw=l, line=i + 1)
                i += 1

        # 3. 解析 globals.jaf & constants.jaf
        for gfn in ('globals.jaf', 'constants.jaf'):
            gpath = os.path.join(src_dir, gfn)
            if not os.path.exists(gpath):
                continue
            gtext = from_sj(open(gpath, encoding='utf-8').read(), fwd)
            for idx, raw_l in enumerate(gtext.split('\n'), 1):
                gl = raw_l.strip()
                if not gl or gl.startswith('//') or gl.startswith('globalgroup') or gl in ('{', '};', '}'):
                    continue
                if gl.endswith(';'):
                    decl = gl[:-1].split('=', 1)[0].strip()
                    decl_no_arr = re.sub(r'\[[^\]]*\]$', '', decl).strip()
                    mg = re.match(r'^(.+?)\s+([A-Za-z_一-鿿぀-ヿ][0-9A-Za-z_一-鿿぀-ヿ:]*)$', decl_no_arr)
                    if mg:
                        gtype, gname = mg.group(1).strip(), mg.group(2).strip()
                        if '[' in decl and not gtype.startswith('array@'):
                            gtype = 'array@' + gtype
                        globs[gname] = dict(name=gname, type=gtype, raw=gl, file=gfn, line=idx)
                        short = gname.rsplit('::', 1)[-1]
                        globs_short.setdefault(short, []).append(gname)

        # 4. 解析 HLL/*.hll
        hll_dir = os.path.join(src_dir, 'HLL')
        if os.path.isdir(hll_dir):
            for hfn in sorted(os.listdir(hll_dir)):
                if not hfn.endswith('.hll'):
                    continue
                lib_name = hfn[:-4]
                htext = from_sj(open(os.path.join(hll_dir, hfn), encoding='utf-8').read(), fwd)
                hlist = []
                for idx, raw_l in enumerate(htext.split('\n'), 1):
                    hl = raw_l.strip()
                    if not hl or hl.startswith('//') or '(' not in hl or not hl.endswith(');'):
                        continue
                    ret, fname, params, params_raw = _parse_sig(hl)
                    if fname:
                        hlist.append(dict(
                            lib=lib_name, name=fname, ret=ret,
                            params=params, params_raw=params_raw,
                            sig=hl.rstrip(';'), line=idx,
                        ))
                if hlist:
                    hlls[lib_name] = hlist

        self._base_classes = classes
        self._base_enums = enums
        self._base_delegates = delegates
        self._base_globals = globs
        self._base_globals_short = globs_short
        self._base_func_by_name = func_by_name
        self._base_global_funcs = global_funcs
        self.classes = classes
        self.enums = enums
        self.delegates = delegates
        self.globals = globs
        self.globals_short = globs_short
        self.hlls = hlls
        self.ns_funcs = ns_funcs
        self.func_by_name = func_by_name
        self.global_funcs = global_funcs
        self.all_func_names = sorted(func_by_name.keys())
        self._patch_sig = None
        self.version = ver
        self.build_ms = int((time.time() - t0) * 1000)

    def _sync_new_patches(self, new_patches, base_func_count):
        """将 patches/new__*.jaf 中声明的新 struct/class、enum、delegate、全局变量与函数增量叠加到符号表，不污染基底。"""
        plist = new_patches or []
        psig = tuple((p.get('file', ''), p.get('text', '')) for p in plist)
        if psig == self._patch_sig:
            return
        with self.lock:
            if psig == self._patch_sig:
                return
            if not plist:
                self.classes = self._base_classes
                self.enums = self._base_enums
                self.delegates = self._base_delegates
                self.globals = self._base_globals
                self.globals_short = self._base_globals_short
                self.func_by_name = self._base_func_by_name
                self.global_funcs = self._base_global_funcs
                self.all_func_names = sorted(self.func_by_name.keys())
                self._patch_sig = psig
                return
            classes = dict(self._base_classes)
            enums = dict(self._base_enums)
            delegates = dict(self._base_delegates)
            globs = dict(self._base_globals)
            globs_short = {k: list(v) for k, v in self._base_globals_short.items()}
            func_by_name = {k: list(v) for k, v in self._base_func_by_name.items()}
            global_funcs = list(self._base_global_funcs)

            for p_idx, p in enumerate(plist):
                pfile = p.get('file', 'new.jaf')
                pid = base_func_count + p_idx
                raw_text = p.get('text', '')
                clean_lines = _strip_comments(raw_text).split('\n')
                raw_lines = raw_text.split('\n')
                i, n = 0, len(clean_lines)
                depth = 0
                while i < n:
                    l = clean_lines[i].strip()
                    if depth == 0 and l:
                        m_cls = re.match(r'^(class|struct)\s+([A-Za-z_\u0080-\uffff][0-9A-Za-z_\u0080-\uffff:]*)(?:\s+implements\s+([^{]+))?\s*\{?$', l)
                        if m_cls and ('{' in l or (i + 1 < n and clean_lines[i + 1].strip().startswith('{'))):
                            kind, cname, impl_raw = m_cls.group(1), m_cls.group(2), m_cls.group(3)
                            start_ln = i + 1
                            j = i + 1 if '{' in l else i + 2
                            bdepth = 1
                            members, methods = [], []
                            props = {}
                            access = 'private' if kind == 'class' else 'public'
                            while j < n and bdepth > 0:
                                ml_raw = clean_lines[j]
                                ml = ml_raw.strip()
                                prev_d = bdepth
                                bdepth += ml_raw.count('{') - ml_raw.count('}')
                                if prev_d == 1:
                                    if ml in ('public:', 'private:'):
                                        access = ml[:-1]
                                    elif ml and ml not in ('};', '}'):
                                        head = ml.split('{', 1)[0].strip()
                                        if '(' in head and (ml.endswith(');') or '{' in ml):
                                            ret, mname, params, params_raw = _parse_sig(head)
                                            if mname:
                                                methods.append(dict(
                                                    name=mname, ret=ret, params=params,
                                                    params_raw=params_raw, sig=head.rstrip(';'),
                                                    access=access, line=j + 1, func_id=pid,
                                                ))
                                        elif ml.endswith(';') and not ml.startswith('const '):
                                            decl = ml[:-1].split('=', 1)[0].strip()
                                            decl_no_arr = re.sub(r'\[[^\]]*\]$', '', decl).strip()
                                            mm = re.match(r'^(.+?)\s+([A-Za-z_\u0080-\uffff][0-9A-Za-z_\u0080-\uffff]*)$', decl_no_arr)
                                            if mm:
                                                mtype, mname = mm.group(1).strip(), mm.group(2).strip()
                                                if '[' in decl and not mtype.startswith('array@'):
                                                    mtype = 'array@' + mtype
                                                members.append(dict(
                                                    name=mname, type=mtype, raw=ml,
                                                    access=access, line=j + 1,
                                                ))
                                j += 1
                            end_ln = min(j, n)
                            if cname in classes:
                                # 给已有类追加方法：合并浅拷贝
                                base_c = classes[cname]
                                merged_m = list(base_c['methods']) + methods
                                classes[cname] = dict(base_c, methods=merged_m)
                            else:
                                classes[cname] = dict(
                                    name=cname, kind=kind,
                                    implements=[x.strip() for x in impl_raw.split(',')] if impl_raw else [],
                                    members=members, props=props, methods=methods,
                                    start_line=start_ln, end_line=end_ln,
                                    file='patches\\' + pfile,
                                    raw='\n'.join(raw_lines[i:end_ln]),
                                )
                            i = j
                            continue

                        m_en = re.match(r'^enum\s+([A-Za-z_\u0080-\uffff][0-9A-Za-z_\u0080-\uffff:]*)\s*\{?', l)
                        if m_en and ('{' in l or (i + 1 < n and clean_lines[i + 1].strip().startswith('{'))):
                            ename = m_en.group(1)
                            start_ln = i + 1
                            j = i
                            buf_en = []
                            bdepth = 0
                            started = False
                            while j < n:
                                buf_en.append(clean_lines[j])
                                bdepth += clean_lines[j].count('{') - clean_lines[j].count('}')
                                if '{' in clean_lines[j]:
                                    started = True
                                j += 1
                                if started and bdepth <= 0:
                                    break
                            inner_en = '\n'.join(buf_en)
                            lb, rb = inner_en.find('{'), inner_en.rfind('}')
                            vals = []
                            if lb >= 0 and rb > lb:
                                for tok in inner_en[lb + 1:rb].split(','):
                                    el = tok.strip()
                                    if not el:
                                        continue
                                    if '=' in el:
                                        vn, vv = el.split('=', 1)
                                        vals.append(dict(name=vn.strip(), val=vv.strip(), raw=el, line=start_ln))
                                    else:
                                        vals.append(dict(name=el, val='', raw=el, line=start_ln))
                            enums[ename] = dict(
                                name=ename, kind='enum', values=vals,
                                start_line=start_ln, end_line=min(j, n),
                                file='patches\\' + pfile,
                                raw='\n'.join(raw_lines[i:min(j, n)]),
                            )
                            i = j
                            continue

                        m_dg = re.match(r'^delegate\s+(.+?)\s+([A-Za-z_\u0080-\uffff][0-9A-Za-z_\u0080-\uffff:]*)\s*\(([^)]*)\)\s*;$', l)
                        if m_dg:
                            dret, dname, dparams = m_dg.group(1).strip(), m_dg.group(2).strip(), m_dg.group(3).strip()
                            delegates[dname] = dict(
                                name=dname, kind='delegate', ret=dret, params_raw=dparams,
                                raw=l, file='patches\\' + pfile, line=i + 1,
                            )
                            i += 1
                            continue

                        if '(' in l and not l.endswith(';') and not re.match(r'^(class|struct|interface|enum|delegate|functype|const|globalgroup)\b', l):
                            nxt = next((clean_lines[k].strip() for k in range(i + 1, n) if clean_lines[k].strip()), '')
                            if '{' in l or nxt.startswith('{'):
                                sig = l.rstrip('{').strip()
                                ret, fname, params, params_raw = _parse_sig(sig)
                                if fname:
                                    ent = dict(
                                        id=pid, name=fname, sig=sig, ret=ret,
                                        params=params, params_raw=params_raw,
                                        ord=0, sig_ord=0, file='patches\\' + pfile, line=i + 1,
                                        rt=None, stub=False,
                                    )
                                    func_by_name.setdefault(fname, []).append(ent)
                                    if '::' not in fname:
                                        global_funcs.append(ent)
                        elif l.endswith(';') and '(' not in l and not re.match(r'^(class|struct|interface|enum|delegate|functype|globalgroup)\b', l):
                            decl = l[:-1].split('=', 1)[0].strip()
                            decl = re.sub(r'^const\s+', '', decl).strip()
                            decl_no_arr = re.sub(r'\[[^\]]*\]$', '', decl).strip()
                            mg = re.match(r'^(.+?)\s+([A-Za-z_\u0080-\uffff][0-9A-Za-z_\u0080-\uffff:]*)$', decl_no_arr)
                            if mg:
                                gtype, gname = mg.group(1).strip(), mg.group(2).strip()
                                if '[' in decl and not gtype.startswith('array@'):
                                    gtype = 'array@' + gtype
                                globs[gname] = dict(name=gname, type=gtype, raw=l, file='patches\\' + pfile, line=i + 1)
                                short = gname.rsplit('::', 1)[-1]
                                globs_short.setdefault(short, []).append(gname)

                    depth += clean_lines[i].count('{') - clean_lines[i].count('}')
                    depth = max(0, depth)
                    i += 1

            self.classes = classes
            self.enums = enums
            self.delegates = delegates
            self.globals = globs
            self.globals_short = globs_short
            self.func_by_name = func_by_name
            self.global_funcs = global_funcs
            self.all_func_names = sorted(func_by_name.keys())
            self._patch_sig = psig

    # ----------------------------------------------------------------- 作用域与类型推导

    def _class_of_func(self, func_name: str) -> str | None:
        if not func_name or '::' not in func_name:
            return None
        parts = func_name.split('::')
        # 优先匹配最长前缀类名（如 activity::detail::CActivityWrap::Root::get -> activity::detail::CActivityWrap）
        for k in range(len(parts) - 1, 0, -1):
            cand = '::'.join(parts[:k])
            if cand in self.classes:
                return cand
        return None

    def _find_global(self, name: str, extra_globals: dict | None = None) -> dict | None:
        if extra_globals and name in extra_globals:
            return extra_globals[name]
        if name in self.globals:
            return self.globals[name]
        cands = self.globals_short.get(name)
        if cands:
            return self.globals[cands[0]]
        return None

    def _collect_extra_globals(self, new_patches: list[dict] | None) -> dict:
        extra = {}
        if not new_patches:
            return extra
        for p in new_patches:
            text = _strip_comments(p.get('text', ''))
            depth = 0
            for idx, raw_l in enumerate(text.split('\n'), 1):
                s = raw_l.strip()
                if depth == 0 and s.endswith(';') and '(' not in s and not s.startswith(('class ', 'struct ', 'enum ', 'interface ', 'delegate ')):
                    decl = s[:-1].split('=', 1)[0].strip()
                    decl_no_arr = re.sub(r'\[[^\]]*\]$', '', decl).strip()
                    mg = re.match(r'^(.+?)\s+([A-Za-z_一-鿿぀-ヿ][0-9A-Za-z_一-鿿぀-ヿ:]*)$', decl_no_arr)
                    if mg:
                        gtype, gname = mg.group(1).strip(), mg.group(2).strip()
                        if '[' in decl and not gtype.startswith('array@'):
                            gtype = 'array@' + gtype
                        extra[gname] = dict(name=gname, type=gtype, raw=s, file=p.get('file', ''), line=idx)
                depth += raw_l.count('{') - raw_l.count('}')
                depth = max(0, depth)
        return extra

    def _infer_scope(self, source: str, up_to_line: int, func_name: str, extra_globals: dict) -> tuple[str | None, dict]:
        """返回 (this_class, locals_map: name -> {name, type, line, kind})。"""
        this_cls = self._class_of_func(func_name)
        locs = {}
        clean = _strip_comments(source)
        lines = clean.split('\n')

        # 1. 从函数签名行提取参数与可能的类名
        for li, raw in enumerate(lines[:min(len(lines), 40)]):
            s = raw.strip()
            if not s or s.startswith('{'):
                continue
            if '(' in s and s.endswith(')') and li + 1 < len(lines) and lines[li + 1].strip().startswith('{'):
                _, fn, params, _ = _parse_sig(s)
                if not this_cls and fn:
                    this_cls = self._class_of_func(fn)
                for pty, pname in params:
                    if pname:
                        locs[pname] = dict(name=pname, type=pty, line=li + 1, kind='param')
                break

        # 2. 扫描光标之前的局部变量声明与 foreach 循环变量
        decl_rx = re.compile(
            r'^(?:const\s+)?((?:ref\s+)?(?:array@[^\s]+|int|float|bool|string|[A-Za-z_一-鿿][0-9A-Za-z_一-鿿:<>, ]*?))\s+'
            r'([A-Za-z_一-鿿][0-9A-Za-z_一-鿿]*)\s*(?:\[[^\]]*\]\s*)?(?:=|<-|;)'
        )
        foreach_rx = re.compile(r'^foreach(?:_r)?\s*\(\s*([A-Za-z_一-鿿][0-9A-Za-z_一-鿿]*)\s*:\s*(.+?)\s*\)')
        for_init_rx = re.compile(
            r'^for\s*\(\s*((?:ref\s+)?(?:int|float|bool|string|[A-Za-z_一-鿿][0-9A-Za-z_一-鿿:<>]*))\s+'
            r'([A-Za-z_一-鿿][0-9A-Za-z_一-鿿]*)\b'
        )
        kw_block = {'return', 'if', 'else', 'while', 'for', 'foreach', 'foreach_r', 'switch', 'case', 'goto', 'delete', 'new'}

        limit = min(len(lines), max(up_to_line, 1))
        for li in range(limit):
            s = lines[li].strip()
            if not s:
                continue
            mf = foreach_rx.match(s)
            if mf:
                vname, container_expr = mf.group(1), mf.group(2)
                cty = self.resolve_expr_type(container_expr, this_cls, locs, extra_globals)
                ety = unwrap_array_elem(cty) if cty else None
                locs[vname] = dict(name=vname, type=ety or 'var', line=li + 1, kind='local')
                continue
            mfi = for_init_rx.match(s)
            if mfi:
                vty, vname = mfi.group(1).strip(), mfi.group(2).strip()
                if vty not in kw_block:
                    locs[vname] = dict(name=vname, type=vty, line=li + 1, kind='local')
                continue
            md = decl_rx.match(s)
            if md:
                vty, vname = md.group(1).strip(), md.group(2).strip()
                first_tok = vty.split()[0]
                if first_tok not in kw_block and vname not in kw_block:
                    # 验证类型是合法基础类型、array@、或已知类/接口/枚举/委托
                    base_ty = unwrap_type(vty)
                    is_known = (
                        base_ty in ('int', 'float', 'bool', 'string', 'void', 'lint')
                        or base_ty.startswith('array@')
                        or base_ty in self.classes
                        or base_ty in self.enums
                        or base_ty in self.delegates
                    )
                    if is_known:
                        if '[' in s.split('=', 1)[0] and not base_ty.startswith('array@'):
                            vty = 'array@' + vty
                        locs[vname] = dict(name=vname, type=vty, line=li + 1, kind='local')
        return this_cls, locs

    def _get_class_members_map(self, cname: str) -> tuple[dict, dict, dict]:
        """收集类及其实现接口的 (members_by_name, props_by_name, methods_by_name)。"""
        mem_map, prop_map, meth_map = {}, {}, {}
        visited = set()

        def visit(cn):
            if cn in visited or cn not in self.classes:
                return
            visited.add(cn)
            c = self.classes[cn]
            for m in c['members']:
                mem_map.setdefault(m['name'], (cn, m))
            for pn, p in c['props'].items():
                prop_map.setdefault(pn, (cn, p))
            for mt in c['methods']:
                meth_map.setdefault(mt['name'], []).append((cn, mt))
            for iface in c.get('implements', []):
                visit(iface)

        visit(cname)
        return mem_map, prop_map, meth_map

    def _split_chain(self, expr: str) -> list[tuple[str, str, bool, int]]:
        """把链式表达式切成 [(sep, token, is_call, arity), ...]，处理嵌套括号和下标。"""
        s = expr.strip()
        # 剥离外层成对括号
        while s.startswith('(') and s.endswith(')'):
            d = 0
            ok = True
            for idx, ch in enumerate(s):
                if ch == '(': d += 1
                elif ch == ')': d -= 1
                if d == 0 and idx < len(s) - 1:
                    ok = False; break
            if ok:
                s = s[1:-1].strip()
            else:
                break
        if not s:
            return []

        segs = []
        i, n = 0, len(s)
        cur_sep = ''
        while i < n:
            while i < n and s[i].isspace():
                i += 1
            if i >= n:
                break
            # 识别前缀 new T(...)
            if not segs and s[i:].startswith('new ') and (i + 4 < n):
                i += 4
                while i < n and s[i].isspace():
                    i += 1
                j = i
                ad = 0
                while j < n and (WORD_CH_RX.match(s[j]) or s[j] in ':<>,' or ad > 0):
                    if s[j] == '<': ad += 1
                    elif s[j] == '>': ad = max(0, ad - 1)
                    j += 1
                cname = s[i:j].strip()
                i = j
                if i < n and s[i] == '(':
                    pd = 1; i += 1
                    while i < n and pd > 0:
                        if s[i] == '(': pd += 1
                        elif s[i] == ')': pd -= 1
                        i += 1
                segs.append(('new', cname, True, 0))
            else:
                # 读标识符（可能含 :: 或 <...>）
                j = i
                ad = 0
                if j < n and s[j] == '<':
                    # <OnEvent> 形式
                    k = s.find('>', j)
                    j = k + 1 if k >= 0 else n
                else:
                    while j < n:
                        ch = s[j]
                        if ch == '<':
                            ad += 1; j += 1
                        elif ch == '>':
                            if ad > 0:
                                ad -= 1; j += 1
                            else:
                                break
                        elif WORD_CH_RX.match(ch) or (ch == ':' and j + 1 < n and s[j + 1] == ':') or (ch == ':' and j > i and s[j - 1] == ':'):
                            j += 1
                        elif ad > 0 and ch in ', @':
                            j += 1
                        else:
                            break
                tok = s[i:j].strip()
                i = j
                is_call = False
                arity = 0
                if i < n and s[i] == '(':
                    is_call = True
                    start_p = i + 1
                    pd = 1; i += 1
                    while i < n and pd > 0:
                        if s[i] == '(': pd += 1
                        elif s[i] == ')': pd -= 1
                        i += 1
                    inner = s[start_p:i - 1].strip()
                    arity = len(_split_top_level(inner, ',')) if inner else 0
                if tok:
                    segs.append((cur_sep, tok, is_call, arity))
                elif i == j:
                    break
            # 吞掉紧跟的下标 [expr]
            while i < n and s[i] == '[':
                bd = 1; i += 1
                while i < n and bd > 0:
                    if s[i] == '[': bd += 1
                    elif s[i] == ']': bd -= 1
                    i += 1
                segs.append(('[', '[]', False, 0))
            while i < n and s[i].isspace():
                i += 1
            if i + 1 < n and s[i:i + 2] == '?.':
                cur_sep = '?.'; i += 2
            elif i < n and s[i] == '.':
                cur_sep = '.'; i += 1
            else:
                break
        return segs

    def _resolve_hll_ret(self, lib_name: str, mname: str, arity: int, elem_ty: str | None = None) -> str | None:
        funcs = self.hlls.get(lib_name, [])
        matches = [f for f in funcs if f['name'] == mname]
        if not matches:
            return None
        chosen = next((f for f in matches if len(f['params']) == arity), matches[0])
        ret = chosen['ret']
        if elem_ty:
            ret = ret.replace('array<?>', 'array@' + elem_ty).replace('?', elem_ty)
        return ret

    def resolve_expr_type(self, expr: str, this_cls: str | None, locs: dict, extra_globals: dict) -> str | None:
        segs = self._split_chain(expr)
        if not segs:
            return None
        cur_ty = None
        for idx, (sep, tok, is_call, arity) in enumerate(segs):
            if idx == 0:
                if sep == 'new':
                    cur_ty = tok
                elif tok == 'this':
                    cur_ty = this_cls
                elif is_call and tok in self.classes:
                    # 显式强转 ClassName(x)
                    cur_ty = tok
                elif is_call and tok in self.enums:
                    cur_ty = tok
                elif is_call:
                    # 函数调用（全局函数 / NS::Func）
                    f_hits = self.func_by_name.get(tok, [])
                    if not f_hits and this_cls:
                        f_hits = self.func_by_name.get(this_cls + '::' + tok, [])
                    if f_hits:
                        chosen = next((f for f in f_hits if len(f['params']) == arity), f_hits[0])
                        cur_ty = chosen['ret']
                    else:
                        cur_ty = None
                elif tok in locs:
                    cur_ty = locs[tok]['type']
                elif self._find_global(tok, extra_globals):
                    cur_ty = self._find_global(tok, extra_globals)['type']
                elif tok in self.hlls:
                    cur_ty = 'HLL:' + tok
                elif tok in self.enums:
                    cur_ty = 'ENUM:' + tok
                elif tok in self.classes or tok in self.ns_funcs:
                    cur_ty = 'NS:' + tok
                else:
                    return None
                continue

            if not cur_ty:
                return None

            if sep == '[':
                cur_ty = unwrap_array_elem(cur_ty)
                continue

            # 成员/属性/方法步进
            if cur_ty.startswith('HLL:'):
                lib = cur_ty[4:]
                cur_ty = self._resolve_hll_ret(lib, tok, arity)
                continue

            base = unwrap_type(cur_ty)
            elem = unwrap_array_elem(base)
            if elem is not None:
                # Array.hll 方法（带元素类型特化）
                if tok in ('At', 'First', 'Last'):
                    cur_ty = elem
                elif tok == 'ShallowCopy':
                    cur_ty = base
                else:
                    cur_ty = self._resolve_hll_ret('Array', tok, arity + 1, elem)
                continue
            if base == 'string':
                if tok == 'Split':
                    cur_ty = 'array@string'
                else:
                    cur_ty = self._resolve_hll_ret('String', tok, arity + 1)
                continue
            if base == 'int':
                cur_ty = self._resolve_hll_ret('Int', tok, arity + 1)
                continue
            if base == 'float':
                cur_ty = self._resolve_hll_ret('Float', tok, arity + 1)
                continue
            if base in self.delegates:
                cur_ty = self._resolve_hll_ret('Delegate', tok, arity + 1)
                continue

            if base in self.classes:
                mem_map, prop_map, meth_map = self._get_class_members_map(base)
                if is_call and tok in meth_map:
                    cands = meth_map[tok]
                    chosen = next((mt for _, mt in cands if len(mt['params']) == arity), cands[0][1])
                    cur_ty = chosen['ret']
                elif tok in prop_map:
                    cur_ty = prop_map[tok][1]['type']
                elif tok in mem_map:
                    cur_ty = mem_map[tok][1]['type']
                elif tok in meth_map:
                    cur_ty = meth_map[tok][0][1]['ret']
                else:
                    cur_ty = None
            else:
                cur_ty = None
        return cur_ty

    def _extract_receiver_expr(self, line_before: str) -> str:
        """从光标前一行文本的末尾向前回溯，提取完整的接收者表达式（支持括号和下标嵌套）。"""
        s = line_before.rstrip()
        if not s:
            return ''
        i = len(s) - 1
        pd = bd = ad = 0
        while i >= 0:
            ch = s[i]
            if ch == ')':
                pd += 1
            elif ch == '(':
                if pd == 0:
                    break
                pd -= 1
            elif ch == ']':
                bd += 1
            elif ch == '[':
                if bd == 0:
                    break
                bd -= 1
            elif ch == '>':
                ad += 1
            elif ch == '<':
                if ad > 0:
                    ad -= 1
                else:
                    # 可能是 <OnEvent> 成员开头，继续包含
                    pass
            elif pd == 0 and bd == 0 and ad == 0:
                if ch in ';,{}=+-*/%&|^!~ \t':
                    # 保留 "new Foo()" 里的 "new "
                    if ch in ' \t' and s[:i].rstrip().endswith('new'):
                        i = s[:i].rstrip().rfind('new') - 1
                    break
            i -= 1
        return s[i + 1:].strip()

    # ----------------------------------------------------------------- 1. 智能补全

    def complete(self, source: str, line: int, ch: int, func_name: str = '', new_patches=None) -> dict:
        lines = source.split('\n')
        if line < 0 or line >= len(lines):
            return dict(items=[], from_ch=ch, to_ch=ch)
        cur_line = lines[line]
        ch = max(0, min(ch, len(cur_line)))
        before = cur_line[:ch]

        # 计算当前正在输入的前缀（支持全角字母、汉字与符号标识符）
        m_pre = re.search(r'([0-9A-Za-z_\u0080-\uffff]*)$', before)
        prefix = m_pre.group(1) if m_pre else ''
        from_ch = ch - len(prefix)
        pre_before = before[:from_ch]

        extra_globals = self._collect_extra_globals(new_patches)
        this_cls, locs = self._infer_scope(source, line + 1, func_name, extra_globals)

        items = []

        # 情况 A：成员/属性/方法补全（. 或 ?.）
        m_dot = re.search(r'(\??\.)\s*$', pre_before)
        if m_dot:
            recv_expr = self._extract_receiver_expr(pre_before[:m_dot.start()])
            recv_ty = self.resolve_expr_type(recv_expr, this_cls, locs, extra_globals)
            items = self._member_completions(recv_ty, prefix)
            return dict(items=items[:80], from_ch=from_ch, to_ch=ch, context=recv_ty or '')

        # 情况 B：作用域/命名空间/枚举补全（::）
        m_ns = re.search(r'([A-Za-z_\u0080-\uffff][0-9A-Za-z_\u0080-\uffff:<>]*)::\s*$', pre_before)
        if m_ns:
            ns = m_ns.group(1)
            items = self._scope_completions(ns, prefix)
            return dict(items=items[:80], from_ch=from_ch, to_ch=ch, context=ns + '::')

        # 情况 C：通用标识符补全（局部变量 + 参数 + 全局 + 类/枚举 + HLL + 函数 + 关键字）
        seen = set()

        def add_item(label, kind, detail, doc='', boost=0, insert=None):
            sc = _fuzzy_score(prefix, label)
            if sc < 0:
                return
            key = (kind, label)
            if key in seen:
                return
            seen.add(key)
            items.append(dict(
                label=label, kind=kind, detail=detail, doc=doc,
                insertText=insert or label, score=sc + boost,
            ))

        # 1) 局部变量与参数（最高权重）
        for v in locs.values():
            add_item(v['name'], 'var', v['type'], '当前函数%s（第 %d 行）' % ('参数' if v['kind'] == 'param' else '局部变量', v['line']), boost=320)

        # 2) 全局变量（含新补丁中的全局变量）
        for g in extra_globals.values():
            add_item(g['name'], 'global', g['type'], '新补丁全局变量（%s）' % g['file'], boost=260)
        for gname, g in self.globals.items():
            short = gname.rsplit('::', 1)[-1]
            add_item(gname, 'global', g['type'], g['raw'], boost=220 if '::' not in gname else 120)
            if short != gname and len(self.globals_short.get(short, [])) == 1:
                add_item(short, 'global', g['type'], g['raw'], boost=180)

        # 3) 关键字与常用片段
        for kw, kk, doc, ins in JAF_KEYWORDS:
            add_item(kw, kk, doc, doc, boost=190, insert=ins.replace('${1}', ''))

        # 4) HLL 库名
        for lib in self.hlls:
            add_item(lib, 'hll', 'HLL 库 (%d 函数)' % len(self.hlls[lib]), '', boost=150)

        # 5) 枚举、类与接口（前缀至少 1 字符或手动 Ctrl+Space）
        for ename, eobj in self.enums.items():
            add_item(ename, 'enum', 'enum (%d 项)' % len(eobj['values']), '', boost=130)
        for cname, cobj in self.classes.items():
            add_item(cname, cobj['kind'], '%s (%d 成员 / %d 方法)' % (cobj['kind'], len(cobj['members']), len(cobj['methods'])), '', boost=110)

        # 6) 全局函数（及前缀 >= 1 时的全部命名空间函数）
        for f in self.global_funcs:
            add_item(f['name'], 'func', f['ret'] or 'void', f['sig'], boost=160)
        if len(prefix) >= 2:
            for fname, flist in self.func_by_name.items():
                if '::' in fname and not fname.endswith(('::get', '::set')):
                    f0 = flist[0]
                    add_item(fname, 'func', f0['ret'] or 'void', f0['sig'], boost=60)

        items.sort(key=lambda x: (-x['score'], x['label']))
        return dict(items=items[:80], from_ch=from_ch, to_ch=ch, context='scope')

    def _member_completions(self, recv_ty: str | None, prefix: str) -> list[dict]:
        if not recv_ty:
            return []
        items = []

        def push(label, kind, detail, doc='', boost=0, insert=None):
            sc = _fuzzy_score(prefix, label)
            if sc < 0:
                return
            items.append(dict(
                label=label, kind=kind, detail=detail, doc=doc,
                insertText=insert or label, score=sc + boost,
            ))

        if recv_ty.startswith('HLL:'):
            lib = recv_ty[4:]
            for hf in self.hlls.get(lib, []):
                push(hf['name'], 'func', hf['ret'] or 'void', hf['sig'], boost=100,
                     insert=hf['name'] + ('()' if not hf['params'] else '('))
            items.sort(key=lambda x: (-x['score'], x['label']))
            return items

        if recv_ty.startswith('ENUM:'):
            return self._scope_completions(recv_ty[5:], prefix)

        if recv_ty.startswith('NS:'):
            return self._scope_completions(recv_ty[3:], prefix)

        base = unwrap_type(recv_ty)
        elem = unwrap_array_elem(base)
        if elem is not None:
            for hf in self.hlls.get('Array', []):
                sig = hf['sig'].replace('array<?>', 'array@' + elem).replace('?', elem)
                ret = hf['ret'].replace('array<?>', 'array@' + elem).replace('?', elem)
                # 去掉第一个 self 参数显示
                push(hf['name'], 'method', ret, sig, boost=120,
                     insert=hf['name'] + ('()' if len(hf['params']) <= 1 else '('))
            items.sort(key=lambda x: (-x['score'], x['label']))
            return items

        hll_builtin = {'string': 'String', 'int': 'Int', 'float': 'Float'}.get(base)
        if hll_builtin or base in self.delegates:
            lib = hll_builtin or 'Delegate'
            for hf in self.hlls.get(lib, []):
                push(hf['name'], 'method', hf['ret'], hf['sig'], boost=120,
                     insert=hf['name'] + ('()' if len(hf['params']) <= 1 else '('))
            items.sort(key=lambda x: (-x['score'], x['label']))
            return items

        if base in self.classes:
            mem_map, prop_map, meth_map = self._get_class_members_map(base)
            for pname, (owner, p) in prop_map.items():
                rw = ('get/set' if p['get_sig'] and p['set_sig'] else ('get' if p['get_sig'] else 'set'))
                push(pname, 'prop', p['type'] or 'prop', '%s::%s (%s)' % (owner, pname, rw), boost=200)
            for mname, (owner, m) in mem_map.items():
                push(mname, 'field', m['type'], '%s.%s — %s' % (owner, mname, m['raw']), boost=160)
            for mname, cands in meth_map.items():
                if mname == base.rsplit('::', 1)[-1] or mname.startswith('~'):
                    continue
                owner, mt = cands[0]
                ov = ' (+%d 重载)' % (len(cands) - 1) if len(cands) > 1 else ''
                push(mname, 'method', (mt['ret'] or 'void') + ov,
                     '%s::%s' % (owner, mt['sig']), boost=140,
                     insert=mname + ('()' if not mt['params'] else '('))
            items.sort(key=lambda x: (-x['score'], x['label']))
        return items

    def _scope_completions(self, ns: str, prefix: str) -> list[dict]:
        items = []

        def push(label, kind, detail, doc='', boost=0, insert=None):
            sc = _fuzzy_score(prefix, label)
            if sc < 0:
                return
            items.append(dict(
                label=label, kind=kind, detail=detail, doc=doc,
                insertText=insert or label, score=sc + boost,
            ))

        if ns in self.enums:
            for v in self.enums[ns]['values']:
                push(v['name'], 'enum_val', '= ' + v['val'] if v['val'] else ns, '%s::%s' % (ns, v['raw']), boost=250)
        if ns in self.hlls:
            for hf in self.hlls[ns]:
                push(hf['name'], 'func', hf['ret'] or 'void', hf['sig'], boost=200,
                     insert=hf['name'] + ('()' if not hf['params'] else '('))
        if ns in self.ns_funcs:
            seen_m = set()
            for f in self.ns_funcs[ns]:
                short = f['name'][len(ns) + 2:]
                if short in seen_m:
                    continue
                seen_m.add(short)
                push(short, 'func', f['ret'] or 'void', f['sig'], boost=180,
                     insert=short + ('()' if not f['params'] else '('))
        # 子命名空间/类/全局（如 activity::detail::）
        pre_ns = ns + '::'
        for cname in self.classes:
            if cname.startswith(pre_ns):
                rest = cname[len(pre_ns):].split('::', 1)[0]
                push(rest, 'class', cname, '', boost=140)
        for gname, g in self.globals.items():
            if gname.startswith(pre_ns):
                rest = gname[len(pre_ns):].split('::', 1)[0]
                push(rest, 'global', g['type'], g['raw'], boost=130)
        items.sort(key=lambda x: (-x['score'], x['label']))
        return items

    # ----------------------------------------------------------------- 2. 光标符号定位（Hover & Definition 共用）

    def _token_at(self, line_text: str, ch: int) -> tuple[str, int, int, str, str]:
        """提取光标处的标识符，返回 (word, start_ch, end_ch, sep_before, recv_expr)。
        sep_before 为 '.' | '?.' | '::' | ''。"""
        n = len(line_text)
        if ch > n:
            ch = n
        # 光标紧贴词尾时向左靠 1 格
        pos = ch - 1 if (ch > 0 and (ch == n or not WORD_CH_RX.match(line_text[ch]))) else ch
        if pos < 0 or pos >= n:
            return '', ch, ch, '', ''
        # 特殊支持 <OnEvent> 成员名
        if line_text[pos] == '<' or (pos > 0 and '<' in line_text[max(0, pos - 40):pos + 1] and '>' in line_text[pos:min(n, pos + 40)]):
            lb = line_text.rfind('<', 0, pos + 1)
            rb = line_text.find('>', pos)
            if lb >= 0 and rb > lb and re.match(r'^<[A-Za-z_一-鿿][0-9A-Za-z_一-鿿]*>$', line_text[lb:rb + 1]):
                word = line_text[lb:rb + 1]
                start, end = lb, rb + 1
            else:
                start = end = pos
                word = ''
        else:
            if not WORD_CH_RX.match(line_text[pos]):
                return '', ch, ch, '', ''
            start = pos
            while start > 0 and WORD_CH_RX.match(line_text[start - 1]):
                start -= 1
            end = pos + 1
            while end < n and WORD_CH_RX.match(line_text[end]):
                end += 1
            word = line_text[start:end]
        if not word:
            return '', ch, ch, '', ''

        pre = line_text[:start]
        m_dot = re.search(r'(\??\.)\s*$', pre)
        if m_dot:
            recv = self._extract_receiver_expr(pre[:m_dot.start()])
            return word, start, end, m_dot.group(1), recv
        m_ns = re.search(r'([A-Za-z_\u0080-\uffff][0-9A-Za-z_\u0080-\uffff:<>]*)::\s*$', pre)
        if m_ns:
            return word, start, end, '::', m_ns.group(1)
        # 若紧跟 :: 且光标在命名空间前缀上，尝试向下延伸识别完整限定名
        return word, start, end, '', ''

    def _resolve_symbol_at(self, source: str, line: int, ch: int, func_name: str, new_patches=None) -> dict | None:
        lines = source.split('\n')
        if line < 0 or line >= len(lines):
            return None
        cur_line = lines[line]
        word, start, end, sep, recv = self._token_at(cur_line, ch)
        if not word:
            return None
        after = cur_line[end:].lstrip()
        is_call = after.startswith('(')
        extra_globals = self._collect_extra_globals(new_patches)
        this_cls, locs = self._infer_scope(source, line + 1, func_name, extra_globals)

        # 情况 1: recv.word / recv?.word
        if sep in ('.', '?.'):
            recv_ty = self.resolve_expr_type(recv, this_cls, locs, extra_globals)
            if not recv_ty:
                return None
            if recv_ty.startswith('HLL:'):
                lib = recv_ty[4:]
                hits = [f for f in self.hlls.get(lib, []) if f['name'] == word]
                if hits:
                    return dict(kind='hll_func', title=f'{lib}.{word}', sigs=[h['sig'] for h in hits],
                                detail=f'HLL 库函数（{lib}.hll）', symbol_name=lib, word=word, start=start, end=end)
                return None
            base = unwrap_type(recv_ty)
            elem = unwrap_array_elem(base)
            if elem is not None:
                hits = [f for f in self.hlls.get('Array', []) if f['name'] == word]
                if hits:
                    sigs = [h['sig'].replace('array<?>', 'array@' + elem).replace('?', elem) for h in hits]
                    return dict(kind='hll_func', title=f'Array.{word}', sigs=sigs,
                                detail=f'内置数组方法（元素类型 {elem}）', symbol_name='Array', word=word, start=start, end=end)
                return None
            hll_lib = {'string': 'String', 'int': 'Int', 'float': 'Float'}.get(base) or ('Delegate' if base in self.delegates else None)
            if hll_lib:
                hits = [f for f in self.hlls.get(hll_lib, []) if f['name'] == word]
                if hits:
                    return dict(kind='hll_func', title=f'{hll_lib}.{word}', sigs=[h['sig'] for h in hits],
                                detail=f'内置 {hll_lib} 库方法', symbol_name=hll_lib, word=word, start=start, end=end)
                return None
            if base in self.classes:
                mem_map, prop_map, meth_map = self._get_class_members_map(base)
                if is_call and word in meth_map:
                    cands = meth_map[word]
                    owner = cands[0][0]
                    full_name = f'{owner}::{word}'
                    f_hits = self.func_by_name.get(full_name, [])
                    return dict(
                        kind='method', title=full_name,
                        sigs=[f['sig'] for f in f_hits] or [mt['sig'] for _, mt in cands],
                        detail=f'{owner} 方法' + (f'（共 {len(f_hits)} 个重载）' if len(f_hits) > 1 else ''),
                        funcs=f_hits, symbol_name=owner, word=word, start=start, end=end,
                    )
                if word in prop_map:
                    owner, p = prop_map[word]
                    f_hits = self.func_by_name.get(f'{owner}::{word}::get', []) + self.func_by_name.get(f'{owner}::{word}::set', [])
                    sigs = [s for s in (p['get_sig'], p['set_sig']) if s]
                    return dict(
                        kind='prop', title=f'{owner}::{word}', sigs=sigs,
                        detail=f'{owner} 属性（类型 {p["type"]}）',
                        funcs=f_hits, symbol_name=owner, word=word, start=start, end=end,
                    )
                if word in mem_map:
                    owner, m = mem_map[word]
                    mtype = unwrap_type(m['type'])
                    return dict(
                        kind='field', title=f'{owner}.{word}', sigs=[m['raw']],
                        detail=f'{owner} 成员变量（类型 {m["type"]}，classes.jaf 第 {m["line"]} 行）',
                        symbol_name=mtype if (mtype in self.classes or mtype in self.enums) else owner,
                        owner_class=owner, member_line=m['line'], word=word, start=start, end=end,
                    )
                if word in meth_map:
                    cands = meth_map[word]
                    owner = cands[0][0]
                    full_name = f'{owner}::{word}'
                    f_hits = self.func_by_name.get(full_name, [])
                    return dict(
                        kind='method', title=full_name,
                        sigs=[f['sig'] for f in f_hits] or [mt['sig'] for _, mt in cands],
                        detail=f'{owner} 方法', funcs=f_hits, symbol_name=owner, word=word, start=start, end=end,
                    )
            return None

        # 情况 2: ns::word
        if sep == '::':
            if recv in self.enums:
                eobj = self.enums[recv]
                hit = next((v for v in eobj['values'] if v['name'] == word), None)
                if hit:
                    return dict(kind='enum_val', title=f'{recv}::{word}', sigs=[hit['raw']],
                                detail=f'枚举 {recv} 成员（classes.jaf 第 {hit["line"]} 行）',
                                symbol_name=recv, word=word, start=start, end=end)
            full = f'{recv}::{word}'
            if full in self.func_by_name:
                f_hits = self.func_by_name[full]
                return dict(kind='func', title=full, sigs=[f['sig'] for f in f_hits],
                            detail=f'函数（{f_hits[0]["file"]} 第 {f_hits[0]["line"]} 行）',
                            funcs=f_hits, word=word, start=start, end=end)
            if full in self.classes:
                c = self.classes[full]
                return dict(kind=c['kind'], title=full,
                            sigs=[f'{c["kind"]} {full}' + (f' implements {", ".join(c["implements"])}' if c['implements'] else '')],
                            detail=f'{len(c["members"])} 成员 / {len(c["props"])} 属性 / {len(c["methods"])} 方法（classes.jaf 第 {c["start_line"]} 行）',
                            symbol_name=full, word=word, start=start, end=end)
            if full in self.globals:
                g = self.globals[full]
                return dict(kind='global', title=full, sigs=[g['raw']],
                            detail=f'全局变量（{g["file"]} 第 {g["line"]} 行）',
                            symbol_name=unwrap_type(g['type']), word=word, start=start, end=end)
            if recv in self.hlls:
                hits = [f for f in self.hlls[recv] if f['name'] == word]
                if hits:
                    return dict(kind='hll_func', title=f'{recv}::{word}', sigs=[h['sig'] for h in hits],
                                detail=f'HLL 库函数（{recv}.hll）', symbol_name=recv, word=word, start=start, end=end)
            return None

        # 情况 3: 裸标识符
        if word == 'this' and this_cls and this_cls in self.classes:
            c = self.classes[this_cls]
            return dict(kind='this', title=f'this ({this_cls})', sigs=[f'{c["kind"]} {this_cls}'],
                        detail=f'当前类实例（{len(c["members"])} 成员 / {len(c["props"])} 属性 / {len(c["methods"])} 方法）',
                        symbol_name=this_cls, word=word, start=start, end=end)
        if word in locs:
            v = locs[word]
            vty = unwrap_type(v['type'])
            return dict(kind=v['kind'], title=word, sigs=[f'{v["type"]} {word}'],
                        detail=f'当前函数{"参数" if v["kind"] == "param" else "局部变量"}（第 {v["line"]} 行）',
                        local_line=v['line'],
                        symbol_name=vty if (vty in self.classes or vty in self.enums) else None,
                        word=word, start=start, end=end)
        if word in self.func_by_name:
            f_hits = self.func_by_name[word]
            return dict(kind='func', title=word, sigs=[f['sig'] for f in f_hits],
                        detail=f'全局函数（{f_hits[0]["file"]} 第 {f_hits[0]["line"]} 行）',
                        funcs=f_hits, word=word, start=start, end=end)
        if word in self.classes:
            c = self.classes[word]
            return dict(kind=c['kind'], title=word,
                        sigs=[f'{c["kind"]} {word}' + (f' implements {", ".join(c["implements"])}' if c['implements'] else '')],
                        detail=f'{len(c["members"])} 成员 / {len(c["props"])} 属性 / {len(c["methods"])} 方法（classes.jaf 第 {c["start_line"]} 行）',
                        symbol_name=word, word=word, start=start, end=end)
        if word in self.enums:
            e = self.enums[word]
            preview = ', '.join(v['name'] for v in e['values'][:8]) + (' …' if len(e['values']) > 8 else '')
            return dict(kind='enum', title=word, sigs=[f'enum {word} {{ {preview} }}'],
                        detail=f'枚举（共 {len(e["values"])} 项，classes.jaf 第 {e["start_line"]} 行）',
                        symbol_name=word, word=word, start=start, end=end)
        if word in self.delegates:
            d = self.delegates[word]
            return dict(kind='delegate', title=word, sigs=[d['raw']],
                        detail=f'委托类型（classes.jaf 第 {d["line"]} 行）', word=word, start=start, end=end)
        g = self._find_global(word, extra_globals)
        if g:
            gty = unwrap_type(g['type'])
            return dict(kind='global', title=g['name'], sigs=[g['raw']],
                        detail=f'全局变量（{g["file"]} 第 {g["line"]} 行）',
                        symbol_name=gty if (gty in self.classes or gty in self.enums) else None,
                        word=word, start=start, end=end)
        if word in self.hlls:
            return dict(kind='hll', title=word, sigs=[f'HLL {word}.hll'],
                        detail=f'引擎原生 HLL 库（共 {len(self.hlls[word])} 个函数）',
                        symbol_name=word, word=word, start=start, end=end)
        return None

    # ----------------------------------------------------------------- 3. Hover & Definition

    def hover(self, source: str, line: int, ch: int, func_name: str = '', new_patches=None) -> dict:
        res = self._resolve_symbol_at(source, line, ch, func_name, new_patches)
        if not res:
            return dict(found=False)
        funcs = res.get('funcs') or []
        return dict(
            found=True,
            kind=res['kind'],
            title=res['title'],
            sigs=res.get('sigs', [])[:8],
            detail=res.get('detail', ''),
            can_goto_func=bool(funcs),
            func_id=funcs[0]['id'] if funcs else None,
            func_rt=funcs[0].get('rt') if funcs else None,
            symbol_name=res.get('symbol_name'),
            local_line=res.get('local_line'),
            word=res.get('word', ''),
            start=res.get('start', ch),
            end=res.get('end', ch),
        )

    def definition(self, source: str, line: int, ch: int, func_name: str = '', new_patches=None) -> dict:
        res = self._resolve_symbol_at(source, line, ch, func_name, new_patches)
        if not res:
            return dict(found=False)
        funcs = res.get('funcs') or []
        if funcs:
            return dict(
                found=True,
                target_type='funcs',
                title=res['title'],
                targets=[dict(id=f['id'], name=f['name'], sig=f['sig'], file=f['file'],
                              line=f['line'], ord=f['ord'], rt=f.get('rt')) for f in funcs],
            )
        if res.get('local_line'):
            return dict(
                found=True,
                target_type='local',
                title=res['title'],
                line=res['local_line'],
                symbol_name=res.get('symbol_name'),
            )
        sym = res.get('owner_class') or res.get('symbol_name')
        if sym and (sym in self.classes or sym in self.enums or sym in self.hlls):
            return dict(
                found=True,
                target_type='symbol',
                symbol_name=sym,
                title=res['title'],
                member_line=res.get('member_line'),
            )
        return dict(found=False)

    # ----------------------------------------------------------------- 4. 函数调用参数提示（Signature Help）

    def signature(self, source: str, line: int, ch: int, func_name: str = '', new_patches=None) -> dict:
        lines = source.split('\n')
        if line < 0 or line >= len(lines):
            return dict(found=False)
        before = lines[line][:max(0, min(ch, len(lines[line])))]
        # 正向扫描当前行：准确追踪字符串引号，找到包裹光标的最近未闭合 '(' 与逗号计数
        stack = []
        in_str = None
        i, n = 0, len(before)
        while i < n:
            c = before[i]
            if in_str:
                if c == '\\' and i + 1 < n:
                    i += 2
                    continue
                if c == in_str:
                    in_str = None
            else:
                if c in '"\'':
                    in_str = c
                elif c == '(':
                    stack.append([i, 0])
                elif c == ')':
                    if stack:
                        stack.pop()
                elif c == ',' and stack:
                    stack[-1][1] += 1
            i += 1
        if not stack:
            return dict(found=False)
        open_pos, commas = stack[-1]
        if open_pos <= 0:
            return dict(found=False)

        # 取 '(' 之前的调用目标
        res = self._resolve_symbol_at(source, line, open_pos, func_name, new_patches)
        if not res:
            return dict(found=False)
        sigs_raw = res.get('sigs', [])
        if not sigs_raw:
            return dict(found=False)
        parsed = []
        for sr in sigs_raw[:8]:
            ret, nm, params, praw = _parse_sig(sr)
            # 对 Array/String/Int/Float/Delegate 的内置方法隐藏第 1 个 self 参数
            disp_params = params
            if res['kind'] == 'hll_func' and res['title'].split('.')[0] in ('Array', 'String', 'Int', 'Float', 'Delegate'):
                if disp_params and disp_params[0][1] == 'self':
                    disp_params = disp_params[1:]
            parsed.append(dict(
                sig=sr,
                ret=ret,
                name=nm,
                params=[f'{t} {p}'.strip() for t, p in disp_params],
            ))
        return dict(
            found=True,
            title=res['title'],
            active_param=commas,
            signatures=parsed,
        )

    # ----------------------------------------------------------------- 5. 右侧「类型定义」面板详情

    def symbol_detail(self, name: str) -> dict:
        if name in self.classes:
            c = self.classes[name]
            return dict(
                found=True,
                kind=c['kind'],
                name=c['name'],
                file=c.get('file', 'classes.jaf'),
                implements=c['implements'],
                start_line=c['start_line'],
                end_line=c['end_line'],
                members=c['members'],
                props=sorted(c['props'].values(), key=lambda p: p['line']),
                methods=c['methods'],
                ns_funcs=self.ns_funcs.get(name, []),
                raw=c['raw'],
            )
        if name in self.enums:
            e = self.enums[name]
            return dict(
                found=True,
                kind='enum',
                name=e['name'],
                file=e.get('file', 'classes.jaf'),
                start_line=e['start_line'],
                end_line=e['end_line'],
                values=e['values'],
                raw=e['raw'],
            )
        if name in self.hlls:
            return dict(
                found=True,
                kind='hll',
                name=name,
                methods=self.hlls[name],
            )
        if name in self.globals:
            g = self.globals[name]
            return dict(found=True, kind='global', name=name, raw=g['raw'], type=g['type'], file=g['file'], line=g['line'])
        return dict(found=False)

    def quick_symbols(self) -> list[list]:
        """供 Ctrl+P Quick Open 使用的类/接口/枚举/HLL 精简列表：[[name, kind_code], ...]。"""
        out = []
        for cname, c in sorted(self.classes.items()):
            out.append([cname, 'I' if c['kind'] == 'interface' else 'C'])
        for ename in sorted(self.enums):
            out.append([ename, 'E'])
        for lib in sorted(self.hlls):
            out.append([lib, 'H'])
        return out
