# -*- coding: utf-8 -*-
"""把 out.jam 规整成 sys4dc 能切分的结构（只写副本，不改原文件）。

1. 嵌在宿主函数体内（紧跟在 lambda 后面）的非 lambda 函数：整块挪到宿主函数结束之后。
2. lambda 前面 `JUMP L` 之后多出来的不可达 `RETURN`：删掉。

  python jam_normalize.py out.jam norm.jam
"""
import sys, re

RE_FUNC = re.compile(r'^FUNC (\d+)\s*$')
RE_LABEL = re.compile(r'^([^\s;:"]+):\s*$')


def main(src, dst):
    L = open(src, encoding='utf-8', errors='surrogateescape').read().split('\n')
    n = len(L)

    def hdr_start(i):
        """FUNC 行 i 的头部注释块起点（含前面的空行）。"""
        j = i
        while j > 0 and (L[j - 1].startswith(';') or not L[j - 1].strip()):
            j -= 1
        return j

    def is_lambda_func(i):
        j = i - 1
        while j >= 0 and L[j].startswith(';'):
            if '<lambda' in L[j] and not L[j][1:].strip().startswith(('ARG ', 'VAR ', 'RETURN:')):
                return True
            j -= 1
        return False

    def func_end(i):
        """FUNC 行 i 的结束：返回 ENDFUNC 行号；没有 ENDFUNC 返回 None。"""
        depth = 0
        j = i + 1
        while j < n:
            if RE_FUNC.match(L[j]):
                if is_lambda_func(j):
                    depth += 1
                else:
                    return None
            elif L[j].startswith('ENDFUNC'):
                if depth == 0:
                    return j
                depth -= 1
            elif L[j].startswith('EOF'):
                return None
            j += 1
        return None

    def prev_code(i):
        j = i - 1
        while j >= 0 and (not L[j].strip() or L[j].startswith(';')):
            j -= 1
        return j

    def next_code(i):
        j = i + 1
        while j < n and (not L[j].strip() or L[j].startswith(';')):
            j += 1
        return j

    moves = []     # (blk_start, blk_end_inclusive, dest_line)
    deletes = []
    i = 0
    while i < n:
        if RE_FUNC.match(L[i]) and is_lambda_func(i):
            e = func_end(i)
            if e is not None:
                # 2. JUMP L / RETURN / lambda
                p = prev_code(hdr_start(i))
                if L[p].strip() == 'RETURN':
                    pp = prev_code(p)
                    q = next_code(e)
                    if L[pp].strip().startswith('JUMP ') and RE_LABEL.match(L[q]) and \
                            RE_LABEL.match(L[q]).group(1) == L[pp].split()[1]:
                        deletes.append(p)
                # 1. lambda 后面紧跟非 lambda 函数
                q = next_code(e)
                m = RE_FUNC.match(L[q]) if q < n else None
                if m and not is_lambda_func(q) and L[p].strip().startswith('JUMP '):
                    e2 = func_end(q)
                    q2 = next_code(e2) if e2 is not None else None
                    if e2 is not None and RE_LABEL.match(L[q2]) and RE_LABEL.match(L[q2]).group(1) == L[p].split()[1]:
                        # 宿主函数的结束：往后找第一个非 lambda 的 FUNC / EOF
                        j = q2
                        while j < n:
                            if RE_FUNC.match(L[j]):
                                if is_lambda_func(j):
                                    j = func_end(j) + 1
                                    continue
                                break
                            if L[j].startswith('EOF'):
                                break
                            j += 1
                        dest = hdr_start(j) if RE_FUNC.match(L[j]) else j
                        moves.append((hdr_start(q), e2, dest, m.group(1)))
        i += 1

    for p in deletes:
        print('delete dead RETURN at line', p + 1)
    for s, e, d, fno in moves:
        print('move FUNC %s lines %d-%d -> before line %d' % (fno, s + 1, e + 1, d + 1))

    out = []
    dele = set(deletes)
    skip = {}
    ins = {}
    for s, e, d, fno in moves:
        skip[s] = e
        ins.setdefault(d, []).append((s, e))
    i = 0
    while i < n:
        if i in ins:
            for s, e in ins[i]:
                out.append('')
                out.extend(L[s:e + 1])
                out.append('')
        if i in skip:
            i = skip[i] + 1
            continue
        if i not in dele:
            out.append(L[i])
        i += 1
    open(dst, 'w', encoding='utf-8', errors='surrogateescape', newline='\n').write('\n'.join(out))
    print('lines', n, '->', len(out))


if __name__ == '__main__':
    main(sys.argv[1], sys.argv[2])
