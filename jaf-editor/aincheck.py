# -*- coding: utf-8 -*-
"""AIN v12 构建后字节码安全门（纯 Python，离线零外部依赖，耗时 < 0.2s）。

在部署前自动校验 build\\Rance10.ain 相对干净基底的完整性：
  1. 原有代码段逐字节未改动（仅末尾追加）；
  2. 追加字节码完整可解码、无未知/禁用指令（SH_* / LI_* / ITOLI / I_STRING / FTOS）；
  3. 所有新增/重编 FUNC 条目地址与 FUNC 指令精确对齐；
  4. 所有 JUMP / IFZ / IFNZ / DG_CALL 目标落在合法指令边界且未跨函数越界；
  5. 所有 SWITCH / STRSWITCH 跳转表目标合法且在所属函数内；
  6. 所有 CALLFUNC 目标函数存在且拥有代码；
  7. GLOB 表仅末尾追加（既有全局变量槽位名与类型未改动）。
"""
import struct
import ainstr

# (opcode_int -> (name, nargs_v12)) — extracted from sys4lang bytecode.ml + verify12.ml
OPCODES_V12 = {
    0:('PUSH',1), 1:('POP',0), 2:('REF',0), 3:('REFREF',0), 4:('PUSHGLOBALPAGE',0),
    5:('PUSHLOCALPAGE',0), 6:('INV',0), 7:('NOT',0), 8:('COMPL',0), 9:('ADD',0),
    10:('SUB',0), 11:('MUL',0), 12:('DIV',0), 13:('MOD',0), 14:('AND',0),
    15:('OR',0), 16:('XOR',0), 17:('LSHIFT',0), 18:('RSHIFT',0), 19:('LT',0),
    20:('GT',0), 21:('LTE',0), 22:('GTE',0), 23:('NOTE',0), 24:('EQUALE',0),
    25:('ASSIGN',0), 26:('PLUSA',0), 27:('MINUSA',0), 28:('MULA',0), 29:('DIVA',0),
    30:('MODA',0), 31:('ANDA',0), 32:('ORA',0), 33:('XORA',0), 34:('LSHIFTA',0),
    35:('RSHIFTA',0), 36:('F_ASSIGN',0), 37:('F_PLUSA',0), 38:('F_MINUSA',0), 39:('F_MULA',0),
    40:('F_DIVA',0), 41:('DUP2',0), 42:('DUP_X2',0), 43:('CMP',0), 44:('JUMP',1),
    45:('IFZ',1), 46:('IFNZ',1), 47:('RETURN',0), 48:('CALLFUNC',1), 49:('INC',0),
    50:('DEC',0), 51:('FTOI',0), 52:('ITOF',0), 53:('F_INV',0), 54:('F_ADD',0),
    55:('F_SUB',0), 56:('F_MUL',0), 57:('F_DIV',0), 58:('F_LT',0), 59:('F_GT',0),
    60:('F_LTE',0), 61:('F_GTE',0), 62:('F_NOTE',0), 63:('F_EQUALE',0), 64:('F_PUSH',1),
    65:('S_PUSH',1), 66:('S_POP',0), 67:('S_ADD',0), 68:('S_ASSIGN',0), 69:('S_PLUSA',0),
    70:('S_REF',0), 71:('S_REFREF',0), 72:('S_NOTE',0), 73:('S_EQUALE',0), 74:('SF_CREATE',0),
    75:('SF_CREATEPIXEL',0), 76:('SF_CREATEALPHA',0), 77:('SR_POP',0), 78:('SR_ASSIGN',0), 79:('SR_REF',1),
    80:('SR_REFREF',0), 81:('A_ALLOC',0), 82:('A_REALLOC',0), 83:('A_FREE',0), 84:('A_NUMOF',0),
    85:('A_COPY',0), 86:('A_FILL',0), 87:('C_REF',0), 88:('C_ASSIGN',0), 89:('MSG',1),
    90:('CALLHLL',3), 91:('PUSHSTRUCTPAGE',0), 92:('CALLMETHOD',1), 93:('SH_GLOBALREF',1), 94:('SH_LOCALREF',1),
    95:('SWITCH',1), 96:('STRSWITCH',1), 97:('FUNC',1), 98:('EOF',1), 99:('CALLSYS',1),
    100:('SJUMP',0), 101:('CALLONJUMP',0), 102:('SWAP',0), 103:('SH_STRUCTREF',1), 104:('S_LENGTH',0),
    105:('S_LENGTHBYTE',0), 106:('I_STRING',0), 107:('CALLFUNC2',0), 108:('DUP2_X1',0), 109:('R_ASSIGN',0),
    110:('FT_ASSIGNS',0), 111:('ASSERT',0), 112:('S_LT',0), 113:('S_GT',0), 114:('S_LTE',0),
    115:('S_GTE',0), 116:('S_LENGTH2',0), 117:('S_LENGTHBYTE2',0), 118:('NEW',2), 119:('DELETE',0),
    120:('CHECKUDO',0), 121:('A_REF',0), 122:('DUP',0), 123:('DUP_U2',0), 124:('SP_INC',0),
    125:('SP_DEC',0), 126:('ENDFUNC',1), 127:('R_EQUALE',0), 128:('R_NOTE',0), 129:('SH_LOCALCREATE',2),
    130:('SH_LOCALDELETE',1), 131:('STOI',0), 132:('A_PUSHBACK',0), 133:('A_POPBACK',0), 134:('S_EMPTY',0),
    135:('A_EMPTY',0), 136:('A_ERASE',0), 137:('A_INSERT',0), 138:('SH_LOCALINC',1), 139:('SH_LOCALDEC',1),
    140:('SH_LOCALASSIGN',2), 141:('ITOB',0), 142:('S_FIND',0), 143:('S_GETPART',0), 144:('A_SORT',0),
    145:('S_PUSHBACK',0), 146:('S_POPBACK',0), 147:('FTOS',0), 148:('S_MOD',1), 149:('S_PLUSA2',0),
    150:('OBJSWAP',1), 151:('S_ERASE',0), 152:('SR_REF2',1), 153:('S_ERASE2',0), 154:('S_PUSHBACK2',0),
    155:('S_POPBACK2',0), 156:('ITOLI',0), 157:('LI_ADD',0), 158:('LI_SUB',0), 159:('LI_MUL',0),
    160:('LI_DIV',0), 161:('LI_MOD',0), 162:('LI_ASSIGN',0), 163:('LI_PLUSA',0), 164:('LI_MINUSA',0),
    165:('LI_MULA',0), 166:('LI_DIVA',0), 167:('LI_MODA',0), 168:('LI_ANDA',0), 169:('LI_ORA',0),
    170:('LI_XORA',0), 171:('LI_LSHIFTA',0), 172:('LI_RSHIFTA',0), 173:('LI_INC',0), 174:('LI_DEC',0),
    175:('A_FIND',0), 176:('A_REVERSE',0), 177:('SH_SR_ASSIGN',0), 178:('SH_MEM_ASSIGN_LOCAL',2), 179:('A_NUMOF_GLOB_1',1),
    180:('A_NUMOF_STRUCT_1',1), 181:('SH_MEM_ASSIGN_IMM',2), 182:('SH_LOCALREFREF',1), 183:('SH_LOCALASSIGN_SUB_IMM',2), 184:('SH_IF_LOC_LT_IMM',3),
    185:('SH_IF_LOC_GE_IMM',3), 186:('SH_LOCREF_ASSIGN_MEM',2), 187:('PAGE_REF',1), 188:('SH_GLOBAL_ASSIGN_LOCAL',2), 189:('SH_STRUCTREF_GT_IMM',2),
    190:('SH_STRUCT_ASSIGN_LOCALREF_ITOB',2), 191:('SH_LOCAL_ASSIGN_STRUCTREF',2), 192:('SH_IF_STRUCTREF_NE_LOCALREF',3), 193:('SH_IF_STRUCTREF_GT_IMM',3), 194:('SH_STRUCTREF_CALLMETHOD_NO_PARAM',2),
    195:('SH_STRUCTREF2',2), 196:('SH_REF_STRUCTREF2',2), 197:('SH_STRUCTREF3',3), 198:('SH_STRUCTREF2_CALLMETHOD_NO_PARAM',-1), 199:('SH_IF_STRUCTREF_Z',2),
    200:('SH_IF_STRUCT_A_NOT_EMPTY',2), 201:('SH_IF_LOC_GT_IMM',3), 202:('SH_IF_STRUCTREF_NE_IMM',3), 203:('THISCALLMETHOD_NOPARAM',1), 204:('SH_IF_LOC_NE_IMM',3),
    205:('SH_IF_STRUCTREF_EQ_IMM',3), 206:('SH_GLOBAL_ASSIGN_IMM',2), 207:('SH_LOCALSTRUCT_ASSIGN_IMM',3), 208:('SH_STRUCT_A_PUSHBACK_LOCAL_STRUCT',2), 209:('SH_GLOBAL_A_PUSHBACK_LOCAL_STRUCT',2),
    210:('SH_LOCAL_A_PUSHBACK_LOCAL_STRUCT',2), 211:('SH_IF_SREF_NE_STR0',2), 212:('SH_S_ASSIGN_REF',0), 213:('SH_A_FIND_SREF',0), 214:('SH_SREF_EMPTY',0),
    215:('SH_STRUCTSREF_EQ_LOCALSREF',2), 216:('SH_LOCALSREF_EQ_STR0',2), 217:('SH_STRUCTSREF_NE_LOCALSREF',2), 218:('SH_LOCALSREF_NE_STR0',2), 219:('SH_STRUCT_SR_REF',2),
    220:('SH_STRUCT_S_REF',1), 221:('S_REF2',1), 222:('SH_REF_LOCAL_ASSIGN_STRUCTREF2',3), 223:('SH_GLOBAL_S_REF',1), 224:('SH_LOCAL_S_REF',1),
    225:('SH_LOCALREF_SASSIGN_LOCALSREF',2), 226:('SH_LOCAL_APUSHBACK_LOCALSREF',2), 227:('SH_S_ASSIGN_CALLSYS19',0), 228:('SH_S_ASSIGN_STR0',1), 229:('SH_SASSIGN_LOCALSREF',1),
    230:('SH_STRUCTREF_SASSIGN_LOCALSREF',2), 231:('SH_LOCALSREF_EMPTY',1), 232:('SH_GLOBAL_APUSHBACK_LOCALSREF',2), 233:('SH_STRUCT_APUSHBACK_LOCALSREF',2), 234:('SH_STRUCTSREF_EMPTY',1),
    235:('SH_GLOBALSREF_EMPTY',1), 236:('SH_SASSIGN_STRUCTSREF',1), 237:('SH_SASSIGN_GLOBALSREF',1), 238:('SH_STRUCTSREF_NE_STR0',2), 239:('SH_GLOBALSREF_NE_STR0',2),
    240:('SH_LOC_LT_IMM_OR_LOC_GE_IMM',3), 241:('A_SORT_MEM',0), 242:('DG_SET',0), 243:('DG_ADD',0), 244:('DG_CALL',2),
    245:('DG_NUMOF',0), 246:('DG_EXIST',0), 247:('DG_ERASE',0), 248:('DG_CLEAR',0), 249:('DG_COPY',0),
    250:('DG_ASSIGN',0), 251:('DG_PLUSA',0), 252:('DG_POP',0), 253:('DG_NEW_FROM_METHOD',0), 254:('DG_MINUSA',0),
    255:('DG_CALLBEGIN',1), 256:('DG_NEW',0), 257:('DG_STR_TO_METHOD',1), 258:('OP_0X102',0), 259:('X_GETENV',0),
    260:('X_SET',0), 261:('X_ICAST',1), 262:('X_OP_SET',1), 263:('OP_0X107',0), 264:('OP_0X108',0),
    265:('OP_0X109',0), 266:('X_DUP',1), 267:('X_MOV',2), 268:('X_REF',1), 269:('X_ASSIGN',1),
    270:('X_A_INIT',1), 271:('X_A_SIZE',0), 272:('X_TO_STR',1),
}


FORBIDDEN_OPS = {
    'ITOLI', 'I_STRING', 'FTOS', 'CALLONJUMP',
    'LI_ADD', 'LI_SUB', 'LI_MUL', 'LI_DIV', 'LI_MOD',
    'LI_ASSIGN', 'LI_PLUSA', 'LI_MINUSA', 'LI_MULA', 'LI_DIVA', 'LI_MODA', 'LI_INC', 'LI_DEC',
}


def _is_forbidden(name):
    return name in FORBIDDEN_OPS or name.startswith('SH_') or name.startswith('LI_')


def _skip_type(buf, pos):
    _, _, rank = struct.unpack_from('<iii', buf, pos)
    pos += 12
    if rank:
        pos = _skip_type(buf, pos)
    return pos


def _read_type_raw(buf, pos):
    start = pos
    end = _skip_type(buf, pos)
    return bytes(buf[start:end]), end


def _skip_vars(buf, pos, n, initval=True):
    for _ in range(n):
        pos = buf.index(b'\x00', pos) + 1
        pos = buf.index(b'\x00', pos) + 1
        t = struct.unpack_from('<i', buf, pos)[0]
        pos = _skip_type(buf, pos)
        if initval:
            has_init = struct.unpack_from('<i', buf, pos)[0]
            pos += 4
            if has_init:
                if t == 12:
                    pos = buf.index(b'\x00', pos) + 1
                elif t not in ainstr.NO_INITVAL:
                    pos += 4
    return pos


def _parse_sections(buf):
    """Parse CODE, FUNC, GLOB, STRT, ENUM, DELG, FNCT, SWI0 from a decompressed AIN v12 buffer."""
    n = len(buf)
    pos = 0
    vers = 0
    code_start = 0
    code_len = 0
    funcs = []      # list of (index, address, name)
    globs = []      # list of (name, type_bytes, group_idx)
    strts = []      # list of (name, ifaces_bytes, ctor, dtor, members_bytes)
    enums = []      # list of name
    delgs = []      # list of (name, sig_bytes)
    fncts = []      # list of (name, sig_bytes)
    switches = []   # list of (default_addr, [case_addrs])
    while pos + 4 < n:
        tag = bytes(buf[pos:pos + 4]).decode('latin1')
        pos += 4
        if tag in ('VERS', 'KEYC', 'MAIN', 'MSGF', 'GVER', 'OJMP'):
            v = struct.unpack_from('<i', buf, pos)[0]
            pos += 4
            if tag == 'VERS':
                vers = v
        elif tag == 'CODE':
            code_len = struct.unpack_from('<i', buf, pos)[0]
            pos += 4
            code_start = pos
            pos += code_len
        elif tag == 'FUNC':
            cnt = struct.unpack_from('<i', buf, pos)[0]
            pos += 4
            for idx in range(cnt):
                addr = struct.unpack_from('<i', buf, pos)[0]
                pos += 4
                end = buf.index(b'\x00', pos)
                name = bytes(buf[pos:end]).decode('gbk', 'replace')
                pos = end + 1
                pos = _skip_type(buf, pos)
                _, nv, _, _ = struct.unpack_from('<iiii', buf, pos)
                pos += 16
                pos = _skip_vars(buf, pos, nv)
                funcs.append((idx, addr, name))
        elif tag == 'GLOB':
            cnt = struct.unpack_from('<i', buf, pos)[0]
            pos += 4
            for _ in range(cnt):
                end = buf.index(b'\x00', pos)
                name = bytes(buf[pos:end]).decode('gbk', 'replace')
                pos = end + 1
                pos = buf.index(b'\x00', pos) + 1
                tbytes, pos = _read_type_raw(buf, pos)
                grp = struct.unpack_from('<i', buf, pos)[0]
                pos += 4
                globs.append((name, tbytes, grp))
        elif tag == 'GSET':
            cnt = struct.unpack_from('<i', buf, pos)[0]
            pos += 4
            for _ in range(cnt):
                _, t = struct.unpack_from('<ii', buf, pos)
                pos += 8
                if t == 12:
                    pos = buf.index(b'\x00', pos) + 1
                else:
                    pos += 4
        elif tag == 'STRT':
            cnt = struct.unpack_from('<i', buf, pos)[0]
            pos += 4
            for _ in range(cnt):
                end = buf.index(b'\x00', pos)
                sname = bytes(buf[pos:end]).decode('gbk', 'replace')
                pos = end + 1
                ifaces_start = pos
                ni = struct.unpack_from('<i', buf, pos)[0]
                pos += 4 + 8 * ni
                ifaces_bytes = bytes(buf[ifaces_start:pos])
                ctor, dtor, nm = struct.unpack_from('<iii', buf, pos)
                pos += 12
                mem_start = pos
                pos = _skip_vars(buf, pos, nm)
                mem_bytes = bytes(buf[mem_start:pos])
                strts.append((sname, ifaces_bytes, ctor, dtor, mem_bytes))
        elif tag == 'MSG0':
            cnt = struct.unpack_from('<i', buf, pos)[0]
            pos += 4
            for _ in range(cnt):
                pos = buf.index(b'\x00', pos) + 1
        elif tag == 'MSG1':
            cnt = struct.unpack_from('<i', buf, pos)[0]
            pos += 8
            for _ in range(cnt):
                ln = struct.unpack_from('<i', buf, pos)[0]
                pos += 4 + ln
        elif tag == 'HLL0':
            cnt = struct.unpack_from('<i', buf, pos)[0]
            pos += 4
            for _ in range(cnt):
                pos = buf.index(b'\x00', pos) + 1
                nf = struct.unpack_from('<i', buf, pos)[0]
                pos += 4
                for _ in range(nf):
                    pos = buf.index(b'\x00', pos) + 1
                    _, na = struct.unpack_from('<ii', buf, pos)
                    pos += 8
                    for _ in range(na):
                        pos = buf.index(b'\x00', pos) + 1
                        pos += 4
        elif tag == 'SWI0':
            cnt = struct.unpack_from('<i', buf, pos)[0]
            pos += 4
            for _ in range(cnt):
                _, default_addr, nc = struct.unpack_from('<iii', buf, pos)
                pos += 12
                cases = []
                for _ in range(nc):
                    _, caddr = struct.unpack_from('<ii', buf, pos)
                    pos += 8
                    cases.append(caddr)
                switches.append((default_addr, cases))
        elif tag == 'SLBL':
            cnt = struct.unpack_from('<i', buf, pos)[0]
            pos += 4
            for _ in range(cnt):
                pos = buf.index(b'\x00', pos) + 1
                pos += 4
        elif tag == 'STR0' or tag == 'FNAM' or tag == 'OBJG':
            cnt = struct.unpack_from('<i', buf, pos)[0]
            pos += 4
            for _ in range(cnt):
                pos = buf.index(b'\x00', pos) + 1
        elif tag == 'ENUM':
            cnt = struct.unpack_from('<i', buf, pos)[0]
            pos += 4
            for _ in range(cnt):
                end = buf.index(b'\x00', pos)
                enums.append(bytes(buf[pos:end]).decode('gbk', 'replace'))
                pos = end + 1
        elif tag in ('FNCT', 'DELG'):
            pos += 4  # size field (may include header delta; parse entries directly)
            cnt = struct.unpack_from('<i', buf, pos)[0]
            pos += 4
            out_list = fncts if tag == 'FNCT' else delgs
            for _ in range(cnt):
                end = buf.index(b'\x00', pos)
                tname = bytes(buf[pos:end]).decode('gbk', 'replace')
                pos = end + 1
                sig_start = pos
                pos = _skip_type(buf, pos)
                _, nv = struct.unpack_from('<ii', buf, pos)
                pos += 8
                pos = _skip_vars(buf, pos, nv)
                out_list.append((tname, bytes(buf[sig_start:pos])))
        else:
            raise ValueError('Unknown AIN section tag: %r at 0x%x' % (tag, pos - 4))
    return dict(vers=vers, code_start=code_start, code_len=code_len,
                funcs=funcs, globs=globs, strts=strts, enums=enums,
                delgs=delgs, fncts=fncts, switches=switches)


def _check_type_tables_append_only(base_sec, new_sec, errors, prefix=''):
    """校验 STRT / ENUM / DELG / FNCT 相对基线仅末尾追加，且既有类/结构体成员与接口布局零改动。"""
    # STRT: 既有类成员与接口不可变动（防止旧存档反序列化崩溃）
    b_strts, n_strts = base_sec['strts'], new_sec['strts']
    if len(n_strts) < len(b_strts):
        errors.append('%s结构体表数量减少（%d -> %d）' % (prefix, len(b_strts), len(n_strts)))
    else:
        for i, (bn, bif, _bc, _bd, bmem) in enumerate(b_strts):
            nn, nif, _nc, _nd, nmem = n_strts[i]
            if (bn, bif, bmem) != (nn, nif, nmem):
                errors.append('%s既有类/结构体 #%d（%s）成员变量或接口布局被改动（会破坏旧存档，已拦截）' % (prefix, i, bn))
                break

    # ENUM / DELG / FNCT: 仅末尾追加
    for label, key in [('枚举表 ENUM', 'enums'), ('委托表 DELG', 'delgs'), ('函数类型表 FNCT', 'fncts')]:
        b_tbl, n_tbl = base_sec[key], new_sec[key]
        if len(n_tbl) < len(b_tbl):
            errors.append('%s%s数量减少（%d -> %d）' % (prefix, label, len(b_tbl), len(n_tbl)))
        else:
            for i in range(len(b_tbl)):
                if b_tbl[i] != n_tbl[i]:
                    nm = b_tbl[i] if isinstance(b_tbl[i], str) else b_tbl[i][0]
                    errors.append('%s既有 %s #%d（%s）被改动' % (prefix, label, i, nm))
                    break


def check_patched_ain(base_path, patched_path):
    """校验 patched_path 相对 base_path 的字节码与表结构安全性。
    返回 (ok: bool, report: str, stats: dict)。"""
    errors = []
    warnings = []
    base_buf = ainstr.load(base_path)
    new_buf = ainstr.load(patched_path)
    b = _parse_sections(base_buf)
    p = _parse_sections(new_buf)

    if p['vers'] < 11:
        return True, '非 AIN v11+（v%d），跳过 v12 安全门校验。' % p['vers'], {}

    base_clen = b['code_len']
    new_clen = p['code_len']
    if new_clen < base_clen:
        errors.append('代码段缩小（%d -> %d 字节）' % (base_clen, new_clen))
    else:
        bcode = memoryview(base_buf)[b['code_start']:b['code_start'] + base_clen]
        ncode_prefix = memoryview(new_buf)[p['code_start']:p['code_start'] + base_clen]
        if bcode != ncode_prefix:
            errors.append('原有代码段前 %d 字节发生了意外改动' % base_clen)

    # 校验 GLOB 表仅末尾追加
    if len(p['globs']) < len(b['globs']):
        errors.append('全局变量数量减少（%d -> %d）' % (len(b['globs']), len(p['globs'])))
    else:
        for i, (bn, bt, bg) in enumerate(b['globs']):
            pn, pt, pg = p['globs'][i]
            if (bn, bt, bg) != (pn, pt, pg):
                errors.append('既有全局变量 #%d（%s）被改动（名/类型/分组不一致）' % (i, bn))
                break

    # 校验 STRT / ENUM / DELG / FNCT 仅末尾追加（既有类成员布局零改动）
    _check_type_tables_append_only(b, p, errors)

    # 校验 FUNC 表数量未减少
    if len(p['funcs']) < len(b['funcs']):
        errors.append('函数表数量减少（%d -> %d）' % (len(b['funcs']), len(p['funcs'])))

    func_names = {idx: name for idx, _, name in p['funcs']}
    func_addrs = {idx: addr for idx, addr, _ in p['funcs']}
    nr_funcs = len(p['funcs'])
    nr_strts = len(p['strts'])

    # 校验新增结构体的 ctor / dtor 指向合法有代码函数
    for si in range(len(b['strts']), nr_strts):
        sn, _, sc, sd, _ = p['strts'][si]
        if sc != -1 and (sc < 0 or sc >= nr_funcs or func_addrs.get(sc, -1) <= 0):
            errors.append('新增结构体 %s (#%d) 构造函数 #%d 无效或无代码' % (sn, si, sc))
        if sd != -1 and (sd < 0 or sd >= nr_funcs or func_addrs.get(sd, -1) <= 0):
            errors.append('新增结构体 %s (#%d) 析构函数 #%d 无效或无代码' % (sn, si, sd))

    # 解码追加代码段 [base_clen .. new_clen)
    ncode = memoryview(new_buf)[p['code_start']:p['code_start'] + new_clen]
    insns = []  # (addr, op_name, args)
    addr_set = set()
    func_instr_addrs = set()
    forbidden_hits = []
    pos = base_clen
    while pos < new_clen:
        if pos + 2 > new_clen:
            errors.append('追加代码段在 0x%x 处截断' % pos)
            break
        op_code = struct.unpack_from('<H', ncode, pos)[0]
        info = OPCODES_V12.get(op_code)
        if info is None:
            errors.append('追加代码段 0x%x 处出现未知指令 0x%04x' % (pos, op_code))
            break
        op_name, nargs = info
        end_pos = pos + 2 + 4 * nargs
        if end_pos > new_clen:
            errors.append('指令 %s 在 0x%x 处操作数越界截断' % (op_name, pos))
            break
        args = list(struct.unpack_from('<' + 'i' * nargs, ncode, pos + 2)) if nargs else []
        insns.append((pos, op_name, args))
        addr_set.add(pos)
        if op_name == 'FUNC':
            func_instr_addrs.add(pos)
        if _is_forbidden(op_name):
            forbidden_hits.append((pos, op_name))
        pos = end_pos

    if forbidden_hits:
        sample = ', '.join('%s@0x%x' % (n, a) for a, n in forbidden_hits[:8])
        errors.append('追加代码段含 Rance10 VM 禁用指令（共 %d 处）：%s' % (len(forbidden_hits), sample))

    # 归属函数追踪（支持嵌套 lambda）
    def is_lambda_idx(fid):
        return '<lambda' in func_names.get(fid, '')

    owner_of_addr = {}
    appended_funcs = set()
    stack = []
    for addr, op_name, args in insns:
        if op_name == 'FUNC':
            fid = args[0]
            if fid < 0 or fid >= nr_funcs:
                errors.append('FUNC 0x%x 引用越界函数号 %d' % (addr, fid))
            else:
                appended_funcs.add(fid)
                if not is_lambda_idx(fid):
                    # 新顶层函数开始，清空未闭合栈（如有）
                    stack = [fid]
                else:
                    stack.append(fid)
                expected_addr = addr + 6
                actual_addr = func_addrs.get(fid)
                if actual_addr != expected_addr:
                    errors.append('函数 %s (#%d) 地址不对齐：FUNC 表=0x%x，实际指令后=0x%x' % (
                        func_names.get(fid, '?'), fid, actual_addr or -1, expected_addr))
            owner_of_addr[addr] = stack[-1] if stack else None
        elif op_name == 'ENDFUNC':
            fid = args[0]
            # 跳过内联 lambda 的跳转常落在其 ENDFUNC 或之后，按父函数归属
            if fid in stack:
                while stack and stack[-1] != fid:
                    stack.pop()
                stack.pop()
            owner_of_addr[addr] = stack[-1] if stack else fid
        else:
            owner_of_addr[addr] = stack[-1] if stack else None

    # 检查每个指向追加代码段的 FUNC 表条目是否都在追加段存在对应 FUNC 指令
    for idx, addr, name in p['funcs']:
        if addr >= base_clen and idx not in appended_funcs:
            errors.append('函数 %s (#%d) 地址 0x%x 在追加段，但找不到对应 FUNC 指令' % (name, idx, addr))

    # 校验所有跳转、DG_CALL、SWITCH、CALLFUNC
    checked_jumps = 0
    checked_switches = 0
    checked_calls = 0
    for addr, op_name, args in insns:
        cur_owner = owner_of_addr.get(addr)
        if op_name in ('JUMP', 'IFZ', 'IFNZ') or op_name == 'DG_CALL':
            checked_jumps += 1
            ta = args[0] if op_name != 'DG_CALL' else args[1]
            if ta not in addr_set:
                errors.append('%s@0x%x (%s) 目标 0x%x 不是追加段合法指令边界' % (
                    op_name, addr, func_names.get(cur_owner, '?'), ta))
            else:
                target_owner = owner_of_addr.get(ta)
                if target_owner != cur_owner and ta not in func_instr_addrs:
                    # 允许跳到嵌套在 cur_owner 内的 lambda 的 ENDFUNC 之后（已被归为 cur_owner）
                    errors.append('%s@0x%x (%s) 跨函数跳转到 0x%x (%s)' % (
                        op_name, addr, func_names.get(cur_owner, '?'),
                        ta, func_names.get(target_owner, '?')))
        elif op_name in ('SWITCH', 'STRSWITCH'):
            checked_switches += 1
            sw_idx = args[0]
            if sw_idx < 0 or sw_idx >= len(p['switches']):
                errors.append('%s@0x%x 引用越界跳转表 #%d' % (op_name, addr, sw_idx))
            else:
                def_addr, case_addrs = p['switches'][sw_idx]
                targets = list(case_addrs) + ([def_addr] if def_addr != -1 else [])
                for ta in targets:
                    if ta not in addr_set:
                        errors.append('%s@0x%x 跳转表 #%d 目标 0x%x 不在合法指令边界' % (
                            op_name, addr, sw_idx, ta))
                        break
                    if owner_of_addr.get(ta) != cur_owner:
                        errors.append('%s@0x%x 跳转表 #%d 目标 0x%x 落到其他函数 (%s)' % (
                            op_name, addr, sw_idx, ta, func_names.get(owner_of_addr.get(ta), '?')))
                        break
        elif op_name == 'CALLFUNC':
            checked_calls += 1
            fid = args[0]
            if fid < 0 or fid >= nr_funcs or func_addrs.get(fid, -1) <= 0:
                errors.append('CALLFUNC@0x%x (%s) 调用无效/无代码函数 #%d (%s)' % (
                    addr, func_names.get(cur_owner, '?'), fid, func_names.get(fid, '?')))
        elif op_name == 'NEW':
            sno, ctor = args[0], args[1]
            if sno < 0 or sno >= nr_strts:
                errors.append('NEW@0x%x (%s) 引用越界结构体 #%d' % (
                    addr, func_names.get(cur_owner, '?'), sno))
            if ctor != -1 and (ctor < 0 or ctor >= nr_funcs or func_addrs.get(ctor, -1) <= 0):
                errors.append('NEW@0x%x (%s) 构造函数 #%d 无效或无代码' % (
                    addr, func_names.get(cur_owner, '?'), ctor))

    stats = dict(
        appended_bytes=max(0, new_clen - base_clen),
        appended_insns=len(insns),
        appended_funcs=len(appended_funcs),
        new_globals=len(p['globs']) - len(b['globs']),
        new_structs=len(p['strts']) - len(b['strts']),
        new_enums=len(p['enums']) - len(b['enums']),
        new_delegates=len(p['delgs']) - len(b['delgs']),
        new_functypes=len(p['fncts']) - len(b['fncts']),
        checked_jumps=checked_jumps,
        checked_switches=checked_switches,
        checked_calls=checked_calls,
        errors=len(errors),
    )
    ok = len(errors) == 0
    if ok:
        extras = []
        if stats['new_globals']:
            extras.append('新增 %d 全局变量' % stats['new_globals'])
        if stats['new_structs']:
            extras.append('新增 %d 结构体/类' % stats['new_structs'])
        if stats['new_enums']:
            extras.append('新增 %d 枚举' % stats['new_enums'])
        if stats['new_delegates']:
            extras.append('新增 %d 委托' % stats['new_delegates'])
        rep = (
            'VM 安全门校验通过：追加 %d 条指令（%d 个函数%s），'
            '核验跳转 %d / 跳转表 %d / 调用 %d，0 禁用指令，0 越界。'
        ) % (
            stats['appended_insns'], stats['appended_funcs'],
            '、' + '、'.join(extras) if extras else '',
            checked_jumps, checked_switches, checked_calls,
        )
    else:
        rep = 'VM 安全门拦截（共 %d 项错误，已禁止部署）：\n  - ' % len(errors) + '\n  - '.join(errors[:20])
    if warnings:
        rep += '\n警告：\n  - ' + '\n  - '.join(warnings[:10])
    return ok, rep, stats


def check_rebuilt_ain(clean_path, deployed_path, rebuilt_path, touched_func_ids):
    """校验写回 out.jam 后由 alice 重建出的 rebuilt_path 的字节码与表结构安全性。
    核验项：
      1. GLOB 表与 deployed_path 完全一致，且相对 clean_path 仅末尾追加；
      2. FUNC 表数量与函数名与 deployed_path 完全一致，且所有有效函数地址均精确对齐 FUNC <id> 指令；
      3. 所有本次写回（原位替换 + 末尾追加）函数及其嵌套 lambda 完整可解码、0 禁用指令、
         所有 JUMP/IFZ/IFNZ/DG_CALL/SWITCH/STRSWITCH 落在合法边界且不跨顶层函数越界、
         所有 CALLFUNC 指向有效函数。
    返回 (ok: bool, report: str, stats: dict)。"""
    errors = []
    c = _parse_sections(ainstr.load(clean_path))
    d = _parse_sections(ainstr.load(deployed_path))
    rbuf = ainstr.load(rebuilt_path)
    r = _parse_sections(rbuf)

    if r['vers'] < 11:
        return True, '非 AIN v11+（v%d），跳过重建安全门校验。' % r['vers'], {}

    # 1. GLOB 校验
    if r['globs'] != d['globs']:
        errors.append('重建 AIN 的 GLOB 表与已部署 AIN 不一致（%d vs %d）' % (len(r['globs']), len(d['globs'])))
    if len(r['globs']) < len(c['globs']):
        errors.append('重建 AIN 的全局变量数量少于干净基底（%d < %d）' % (len(r['globs']), len(c['globs'])))
    else:
        for i, (bn, bt, bg) in enumerate(c['globs']):
            rn, rt, rg = r['globs'][i]
            if (bn, bt, bg) != (rn, rt, rg):
                errors.append('重建 AIN 改动了既有全局变量 #%d（%s）' % (i, bn))
                break

    # 1.2 STRT / ENUM / DELG / FNCT 一致性与仅末尾追加校验
    for label, key in [('STRT', 'strts'), ('ENUM', 'enums'), ('DELG', 'delgs'), ('FNCT', 'fncts')]:
        if r[key] != d[key]:
            errors.append('重建 AIN 的 %s 表与已部署 AIN 不一致（%d vs %d）' % (label, len(r[key]), len(d[key])))
    _check_type_tables_append_only(c, r, errors, prefix='重建 AIN：')

    # 2. FUNC 表数量与名称校验 + 全表地址对齐校验
    if len(r['funcs']) != len(d['funcs']):
        errors.append('重建 AIN 的 FUNC 表长度与已部署 AIN 不一致（%d vs %d）' % (len(r['funcs']), len(d['funcs'])))
    else:
        for (di, _, dn), (ri, _, rn) in zip(d['funcs'], r['funcs']):
            if di != ri or dn != rn:
                errors.append('重建 AIN 的 FUNC #%d 名称不一致（%s vs %s）' % (ri, rn, dn))
                break

    # 1.5 计算 deployed_ain 中原本已对齐的 FUNC 集合（兼容基底 AIN 中历史遗留的无代码 FUNC 项）
    dbuf = ainstr.load(deployed_path)
    dcode = memoryview(dbuf)[d['code_start']:d['code_start'] + d['code_len']]
    d_aligned = set()
    for idx, addr, _ in d['funcs']:
        if 6 <= addr <= d['code_len']:
            op, arg = struct.unpack_from('<Hi', dcode, addr - 6)
            if op == 97 and arg == idx:
                d_aligned.add(idx)

    code_len = r['code_len']
    rcode = memoryview(rbuf)[r['code_start']:r['code_start'] + code_len]
    func_names = {idx: name for idx, _, name in r['funcs']}
    func_addrs = {idx: addr for idx, addr, _ in r['funcs']}
    nr_funcs = len(r['funcs'])
    touched_set = set(touched_func_ids)

    def is_lambda_idx(fid):
        return '<lambda' in func_names.get(fid, '')

    aligned_funcs = 0
    r_aligned = set()
    for idx, addr, name in r['funcs']:
        must_align = (idx in d_aligned) or (idx in touched_set)
        if addr <= 0:
            if must_align:
                errors.append('重建 AIN 函数 %s (#%d) 地址变为 %d' % (name, idx, addr))
            continue
        if addr < 6 or addr > code_len:
            if must_align:
                errors.append('重建 AIN 函数 %s (#%d) 地址 0x%x 越界' % (name, idx, addr))
            continue
        op, arg = struct.unpack_from('<Hi', rcode, addr - 6)
        if op == 97 and arg == idx:
            aligned_funcs += 1
            r_aligned.add(idx)
        elif must_align:
            errors.append('重建 AIN 函数 %s (#%d) 地址 0x%x 未对齐 FUNC 指令（实际 op=%d arg=%d）' % (
                name, idx, addr, op, arg))
            if len(errors) >= 20:
                break

    # 3. 解码并校验每个被写回的顶层函数（含其内联嵌套 lambda）
    top_starts = sorted(
        addr - 6 for idx, addr, _ in r['funcs']
        if idx in r_aligned and not is_lambda_idx(idx)
    )
    import bisect

    checked_insns = 0
    checked_jumps = 0
    checked_switches = 0
    checked_calls = 0
    forbidden_hits = []

    for fid in sorted(set(touched_func_ids)):
        faddr = func_addrs.get(fid, -1)
        if faddr < 6 or faddr > code_len:
            errors.append('被写回函数 #%d (%s) 地址无效：0x%x' % (fid, func_names.get(fid, '?'), faddr))
            continue
        start = faddr - 6
        idx_next = bisect.bisect_right(top_starts, start)
        end_limit = top_starts[idx_next] if idx_next < len(top_starts) else code_len

        insns = []
        addr_set = set()
        pos = start
        while pos < end_limit:
            if pos + 2 > code_len:
                errors.append('重建函数 #%d (%s) 在 0x%x 处截断' % (fid, func_names.get(fid, '?'), pos))
                break
            op_code = struct.unpack_from('<H', rcode, pos)[0]
            info = OPCODES_V12.get(op_code)
            if info is None:
                errors.append('重建函数 #%d (%s) 在 0x%x 处出现未知指令 0x%04x' % (
                    fid, func_names.get(fid, '?'), pos, op_code))
                break
            op_name, nargs = info
            end_pos = pos + 2 + 4 * nargs
            if end_pos > code_len:
                errors.append('重建函数 #%d (%s) 指令 %s 在 0x%x 处操作数越界' % (
                    fid, func_names.get(fid, '?'), op_name, pos))
                break
            args = list(struct.unpack_from('<' + 'i' * nargs, rcode, pos + 2)) if nargs else []
            if pos > start and op_name == 'EOF':
                break
            if pos > start and op_name == 'FUNC' and not is_lambda_idx(args[0]):
                break
            insns.append((pos, op_name, args))
            addr_set.add(pos)
            if _is_forbidden(op_name):
                forbidden_hits.append((pos, op_name, fid))
            pos = end_pos

        checked_insns += len(insns)
        for addr, op_name, args in insns:
            if op_name in ('JUMP', 'IFZ', 'IFNZ') or op_name == 'DG_CALL':
                checked_jumps += 1
                ta = args[0] if op_name != 'DG_CALL' else args[1]
                if ta not in addr_set:
                    errors.append('重建函数 #%d (%s) %s@0x%x 目标 0x%x 不在函数合法指令边界内' % (
                        fid, func_names.get(fid, '?'), op_name, addr, ta))
            elif op_name in ('SWITCH', 'STRSWITCH'):
                checked_switches += 1
                sw_idx = args[0]
                if sw_idx < 0 or sw_idx >= len(r['switches']):
                    errors.append('重建函数 #%d (%s) %s@0x%x 引用越界跳转表 #%d' % (
                        fid, func_names.get(fid, '?'), op_name, addr, sw_idx))
                else:
                    def_addr, case_addrs = r['switches'][sw_idx]
                    targets = list(case_addrs) + ([def_addr] if def_addr != -1 else [])
                    for ta in targets:
                        if ta not in addr_set:
                            errors.append('重建函数 #%d (%s) 跳转表 #%d 目标 0x%x 不在函数合法边界内' % (
                                fid, func_names.get(fid, '?'), sw_idx, ta))
                            break
            elif op_name == 'CALLFUNC':
                checked_calls += 1
                tfid = args[0]
                if tfid < 0 or tfid >= nr_funcs or func_addrs.get(tfid, -1) <= 0:
                    errors.append('重建函数 #%d (%s) CALLFUNC@0x%x 调用无效函数 #%d' % (
                        fid, func_names.get(fid, '?'), addr, tfid))
            elif op_name == 'NEW':
                sno, ctor = args[0], args[1]
                if sno < 0 or sno >= len(r['strts']):
                    errors.append('重建函数 #%d (%s) NEW@0x%x 引用越界结构体 #%d' % (
                        fid, func_names.get(fid, '?'), addr, sno))
                if ctor != -1 and (ctor < 0 or ctor >= nr_funcs or func_addrs.get(ctor, -1) <= 0):
                    errors.append('重建函数 #%d (%s) NEW@0x%x 构造函数 #%d 无效' % (
                        fid, func_names.get(fid, '?'), addr, ctor))

    if forbidden_hits:
        sample = ', '.join('%s@0x%x(FUNC %d)' % (n, a, f) for a, n, f in forbidden_hits[:8])
        errors.append('重建后写回函数含 Rance10 VM 禁用指令（共 %d 处）：%s' % (len(forbidden_hits), sample))

    stats = dict(
        aligned_funcs=aligned_funcs,
        checked_funcs=len(set(touched_func_ids)),
        checked_insns=checked_insns,
        checked_jumps=checked_jumps,
        checked_switches=checked_switches,
        checked_calls=checked_calls,
        new_globals=len(r['globs']) - len(c['globs']),
        new_structs=len(r['strts']) - len(c['strts']),
        new_enums=len(r['enums']) - len(c['enums']),
        new_delegates=len(r['delgs']) - len(c['delgs']),
        errors=len(errors),
    )
    ok = len(errors) == 0
    if ok:
        rep = (
            '重建 AIN 安全门通过：全表 %d 个函数地址精确对齐，写回的 %d 个函数（%d 条指令，'
            '跳转 %d / 跳转表 %d / 调用 %d）0 禁用指令、0 越界。'
        ) % (aligned_funcs, stats['checked_funcs'], checked_insns, checked_jumps, checked_switches, checked_calls)
    else:
        rep = '重建 AIN 安全门拦截（共 %d 项错误，已中止落盘）：\n  - ' % len(errors) + '\n  - '.join(errors[:20])
    return ok, rep, stats


if __name__ == '__main__':
    import sys
    if len(sys.argv) != 3:
        print('Usage: python aincheck.py <base.ain> <patched.ain>')
        sys.exit(2)
    ok, rep, st = check_patched_ain(sys.argv[1], sys.argv[2])
    print(rep)
    sys.exit(0 if ok else 1)
