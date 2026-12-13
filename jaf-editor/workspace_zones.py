# -*- coding: utf-8 -*-
"""
兰斯10 JAF 编辑器 — 工程分区分类器 & 重构行为验证台账

将全部函数确定性地归入 10 个工程分区（覆盖率 100%，零漏项）：
  mod        ⭐ MOD 新增函数
  battle     ⚔️ 战斗系统
  card_skill 🎴 卡牌与技能
  buff_state 🛡️ 支援与状态
  boss       👑 BOSS 机制
  quest_map  🗺️ 任务与地图
  ui         🖥️ UI 与界面
  engine     ⚙️ 引擎与公共库
  story      📖 剧情脚本
  tools      🔧 调试与开发工具

分类原则：
  - 优先依据稳定特征（补丁新声明、remaining.jaf / MOD 函数前缀、命名空间与类名前缀、
    剧情源码文件段与全角剧本命名特征、调试工具命名空间），不强依赖易漂移的单点 FUNC 编号。
  - 保证所有函数（含反编译函数与新补丁声明）100% 落入上述 10 个分区之一。
"""
import os
import re
import json
import time
import hashlib
import tempfile

ZONES = [
    dict(id='mod',        icon='⭐', label='MOD 新增函数',   default_search=True,  desc='MOD 追加函数、remaining.jaf 与新建补丁函数'),
    dict(id='battle',     icon='⚔️', label='战斗系统',       default_search=True,  desc='战斗流程、回合控制、伤害与命中结算'),
    dict(id='card_skill', icon='🎴', label='卡牌与技能',     default_search=True,  desc='卡牌、编队、技能、行动、装备与遗物'),
    dict(id='buff_state', icon='🛡️', label='支援与状态',     default_search=True,  desc='支援效果、异常状态、队长态与 Buff 机制'),
    dict(id='boss',       icon='👑', label='BOSS 机制',      default_search=True,  desc='敌方、魔王/魔人/BOSS 生成、AI 与受击逻辑'),
    dict(id='quest_map',  icon='🗺️', label='任务与地图',     default_search=True,  desc='任务、大地图、区域/国家、回合阶段与事件推进'),
    dict(id='ui',         icon='🖥️', label='UI 与界面',      default_search=True,  desc='场景界面、控件、立绘、文本与通用视图'),
    dict(id='engine',     icon='⚙️', label='引擎与公共库',   default_search=True,  desc='System4 引擎封装、3D/音频/存档、容器与底层工具'),
    dict(id='story',      icon='📖', label='剧情脚本',       default_search=False, desc='对话剧情事件、分支选项与角色剧情脚本'),
    dict(id='tools',      icon='🔧', label='调试与开发工具', default_search=False, desc='内置编辑器、模型查看器、问卷与调试工具'),
]

ZONE_IDS = [z['id'] for z in ZONES]
ZONE_INDEX = {z['id']: i for i, z in enumerate(ZONES)}
ZONE_BY_ID = {z['id']: z for z in ZONES}
DEFAULT_EXCLUDED_ZONES = frozenset(z['id'] for z in ZONES if not z['default_search'])

# --- 稳定前缀/正则规则 ---
_TOOLS_NS = (
    'activityeditor', 'elkeditor', 'stageeditor', 'debug', 'enquate',
    'modelviewer', 'sealtool', 'soundfiltereditor',
)
_TOOLS_PREFIX_RE = re.compile(
    r'^(?:activityeditor|elkeditor|stageeditor|debug|enquate|modelviewer|sealtool|soundfiltereditor)(?:::|$)|'
    r'^(?:Debug|DEBUG_|Test|TEST_)',
)

# 剧情脚本全角/半角编号命名特征（如 ００１／xxx、t２３０／１／xxx、赛丝娜／参战 等；排除 ◎ＭＡＰ 地图控制）
_STORY_NAME_RE = re.compile(
    r'^(?!◎|■|Ｔ|＞)(?:t?[０-９0-9]{1,4}／|１０２剧情测试|瓦古的性爱|狄欧曼语录|'
    r'[^「」]+／(?:参战|キャライベント|裸|结局|追加文本|ＳＴＡＲＴ))'
)

# MOD 新增函数稳定特征（除 remaining.jaf 外，排除 RAND/RGB/RGBA 等全大写系统内置函数）
_MOD_NAME_RE = re.compile(
    r'^(?:(?:R[0-9]|R[A-Z][a-z]|RPP[A-Z]|RB[0-9]|R8[A-Z])[A-Za-z0-9_]*|MOD_|Mod_|mod_|__mod_)'
)

# 支援与状态
_BUFF_NS_RE = re.compile(
    r'^(?:AegisEffect|BadCondition|Condition|Support|Buff|LeaderState|StatusEffect|SkillEffectProcessLeaderState|'
    r'TSupport|TStackSupport|Ｔ生成支援状态|Ｔ支援|Ｔ异常)'
)

# BOSS / 敌方机制
_BOSS_NS_RE = re.compile(
    r'^(?:Enemy|Boss|Maou|DemonKing|SimpleBattleEnemy|m55|Ｔ生成敌|Ｔ敌|Ｔ魔人|Ｔ魔王|Ｔボス|难度调整)'
)

# 战斗系统
_BATTLE_NS_RE = re.compile(
    r'^(?:SceneBattle|Battle|PlayerAttack|AttackDamage|Damage|SimpleBattle(?!Card|Party|Skill|Enemy)|'
    r'SceneSimpleBattle|Combat|HitRate|Critical|Combo|Guard|Counter|SkillEffectProcess|TurnBattle|BattleLog)'
)

# 卡牌与技能（含编队、装备、遗物、角色属性）
_CARD_SKILL_NS_RE = re.compile(
    r'^(?:PlayerCard|Party|SceneParty|Card|Skill|PlayerSkill|PlayerAction|LeaderCard|Organization|Formation|'
    r'Character|Unit|Relic|Equip|Weapon|Item|FoodTicket|LevelUp|ExpCard|GetCard|Admiral|Assistant|'
    r'SimpleBattleCard|SimpleBattleParty|SimpleBattleSkill|ClearPointBonus|PlayerCommonParam|CommonStatus|'
    r'Ｔ卡牌|Ｔ友方卡牌|Ｔ生成卡|Ｔ技能|Ｔ宝物|Ｔ第２部初期卡牌|Tc$)'
)

# 任务与地图 / 回合推进 / 世界与事件
_QUEST_MAP_NS_RE = re.compile(
    r'^(?:Quest|SceneQuest|Map(?!Pair)|SceneMap|Area|Country|Region|World|Dungeon|GameChapter|GameYear|'
    r'GameContext|GlobalContext|SceneAdv|Scenes(?:::|$)|AdvStand|AdvInformation|Chapter2|CompletedTrophy|Trophy|'
    r'Turn|Phase|◎ＭＡＰ|■地图／|＞.*环节|Ｔ回合|Ｔ准备|Ｔ初始化|Ｔ阶段|Ｔ标记|Ｔ确认|Ｔ秘书|フラグ)'
)

# 引擎与公共库（先于通用 UI 匹配底层框架类）
_ENGINE_NS_RE = re.compile(
    r'^(?:CAS|Chipmunk|Seal|Kiwi|Crayfish|advengine|activity$|activity::|sound$|sound::|gamesave$|gamesave::|'
    r'input$|input::|afa$|afa::|_system$|_system::|LocalSave|SaveObject|SceneLoad|SceneSave|'
    r'ExTree|ExValue|GameConfig|Music|MoviePlay|Bgm|RingStand|ArrayHelper|UniqueArray|KeyValueMap|MapPair|'
    r'AFL_|EX_|EXPE|SYS_|Math$|Math::|Array$|Array::|String$|String::|Int$|Int::|Float$|Float::|Delegate$|Delegate::|'
    r'TextFile|VSFile|FileOperation|FileDialog|HTTPDownloader|PCInfo|PassRegister|SystemService|Sys43VM|'
    r'PartsEngine|PartsMotion|PartsStructure|CommonSystemData|Clipboard|InputString|InstallInfo|MainEXFile|'
    r'MarmotModelEngine|MsgSkip|OutputLog|TextSurfaceManager|IbisInputEngine|AnteaterADVLogList|AFAFactory|CGManager)'
)

# UI 与界面组件
_UI_NS_RE = re.compile(
    r'^(?:parts$|parts::|Parts$|Parts::|view$|view::|View$|infoview$|infoview::|menu$|menu::|'
    r'message$|message::|backlog$|backlog::|backscene$|backscene::|config$|config::|'
    r'Scene|Button|TextButton|Thumbnail|Scroll|CommonFrame|CommonMenu|FontProperty|NumberJp|Dialog|Window|'
    r'FriendPanel|ReplayCG|CgView|GameSpeedButton|PlayerDetailStand|ActivityListBox|ActivityVScrollBar|'
    r'ActivityButton|ActivityMultiLineTextBox|ActivityTextBox|CountryButton|QuestButton|'
    r'Ｐ＿|Ａ＿|MWSc)'
)

_NUM_FILE_RE = re.compile(r'^(\d+)\.jaf$')


def _file_num(filename):
    if not filename:
        return None
    m = _NUM_FILE_RE.match(filename)
    return int(m.group(1)) if m else None


def classify_function(f, is_new=False, overrides=None):
    """
    将单个函数条目 f 分类到 ZONES 中的某个 zone id。
    f 至少包含 name、file，可选 func_no、identity_key。
    若 overrides 字典中包含该函数的 identity_key，则优先采用人工持久化的分区归属
    （避免新增剧情写回 out.jam 进入 remaining.jaf / FUNC >= 37698 后被误归为 mod）。
    """
    if overrides:
        ikey = f.get('identity_key') or func_identity_key(f)
        ov = overrides.get(ikey)
        ov_zone = ov.get('zone') if isinstance(ov, dict) else ov
        if ov_zone in ZONE_BY_ID:
            return ov_zone
    if is_new:
        return 'mod'
    name = f.get('name', '') or ''
    fn = f.get('file', '') or ''
    func_no = f.get('func_no')
    ns = name.split('::', 1)[0] if '::' in name else name

    # 1. MOD 新增函数（remaining.jaf 及 MOD 追加函数）
    if fn == 'remaining.jaf':
        return 'mod'
    if func_no is not None and func_no >= 37698:
        return 'mod'
    if '::' not in name and _MOD_NAME_RE.match(name):
        return 'mod'

    # 2. 调试与开发工具
    if ns in _TOOLS_NS or _TOOLS_PREFIX_RE.match(name):
        return 'tools'

    # 3. 剧情脚本（物理剧情段 1835..1947 / 1953..1960 或明确剧情脚本命名）
    fnum = _file_num(fn)
    if fnum is not None and (1835 <= fnum <= 1947 or 1953 <= fnum <= 1960):
        return 'story'
    if '::' not in name and _STORY_NAME_RE.match(name):
        return 'story'

    # 4. 支援与状态（在战斗/卡牌前判定，避免 AegisEffect / BadCondition 被吞）
    if _BUFF_NS_RE.match(name):
        return 'buff_state'

    # 5. BOSS / 敌方机制
    if _BOSS_NS_RE.match(name):
        return 'boss'

    # 6. 战斗系统
    if _BATTLE_NS_RE.match(name):
        return 'battle'

    # 7. 卡牌与技能
    if _CARD_SKILL_NS_RE.match(name):
        return 'card_skill'

    # 8. 任务与地图
    if _QUEST_MAP_NS_RE.match(name):
        return 'quest_map'

    # 9. 引擎与公共库（先于通用 UI，确保 CAS/Activity/Save/GameConfig/Sound/Container 归引擎）
    if _ENGINE_NS_RE.match(name):
        return 'engine'

    # 10. UI 与界面
    if _UI_NS_RE.match(name) or 'View' in ns or 'Button' in ns or 'Panel' in ns or 'Window' in ns or 'Dialog' in ns:
        return 'ui'

    # 11. 剩余通用业务兜底：按所在源码段微调（游戏业务层多在后段，引擎框架多在前段）
    if fnum is not None and fnum >= 1948:
        return 'quest_map'
    if name.startswith(('Ｔ', '＞', '■', '◎')):
        return 'quest_map'
    if 'Battle' in name or 'Damage' in name or 'Attack' in name:
        return 'battle'
    if 'Enemy' in name or 'Boss' in name:
        return 'boss'
    if 'Skill' in name or 'Card' in name or 'Party' in name:
        return 'card_skill'
    if 'Effect' in name or 'Condition' in name or 'Support' in name:
        return 'buff_state'
    if 'Quest' in name or 'Map' in name or 'Event' in name or 'Adv' in name:
        return 'quest_map'
    if 'Scene' in name or 'Ui' in name or 'UI' in name or 'Menu' in name or 'Text' in name or 'Cg' in name or 'Icon' in name:
        return 'ui'

    return 'engine'


def func_identity_key(f):
    """与补丁文件名同源的稳定 24 位十六进制函数身份键（免疫临时 UI id 与 func_no 漂移）。"""
    identity = '%s\0%s\0%d' % (f['name'], f.get('sig_key', ''), f.get('sig_ord', 0))
    return hashlib.sha256(identity.encode('utf-8')).hexdigest()[:24]


# ----------------------------------------------------------------- 验证等级常量与台账

FULL_VERIFIED_STATUSES = frozenset({'roundtrip_verified', 'patch_verified', 'scene_verified'})
ALL_RECORD_STATUSES = frozenset({
    'roundtrip_verified',  # 原样重编通过（A/B 对照）
    'patch_verified',      # 候选补丁通过（A/C 对照）
    'scene_verified',      # 场景通过（完整实机场景）
    'partial_verified',    # 局部分支通过（严禁计入整函数通过）
    'in_progress',         # 重构/验证进行中
})
STATUS_LABELS = {
    'roundtrip_verified': '原样重编通过',
    'patch_verified':     '候选补丁通过',
    'scene_verified':     '场景通过',
    'partial_verified':   '局部分支通过',
    'in_progress':        '重构/验证进行中',
    'recheck':            '已失效·需复验',
}
STATUS_VCODE = {
    'roundtrip_verified': 'v',
    'patch_verified':     'v',
    'scene_verified':     'v',
    'partial_verified':   'l',
    'in_progress':        'p',
    'recheck':            'r',
}


def normalize_verify_status(st):
    """向后兼容旧版 'verified' -> 'roundtrip_verified'。"""
    if st == 'verified':
        return 'roundtrip_verified'
    return st or ''


def is_full_verified(st):
    return normalize_verify_status(st) in FULL_VERIFIED_STATUSES


def _atomic_write_json(path, data):
    os.makedirs(os.path.dirname(path), exist_ok=True)
    tmp = tempfile.NamedTemporaryFile(
        mode='w', dir=os.path.dirname(path),
        encoding='utf-8', newline='\n', delete=False,
    )
    try:
        with tmp:
            json.dump(data, tmp, ensure_ascii=False, indent=2)
        os.replace(tmp.name, path)
    finally:
        if os.path.exists(tmp.name):
            os.remove(tmp.name)


class ZoneOverrides:
    """按 24 位稳定身份键持久化人工分区归属（防止新增剧情等写回后归区漂移）。"""

    def __init__(self, path):
        self.path = path

    def load(self):
        try:
            with open(self.path, 'r', encoding='utf-8') as fh:
                d = json.load(fh)
            if isinstance(d, dict) and isinstance(d.get('overrides'), dict):
                return d
        except Exception:
            pass
        return dict(version=1, overrides={})

    def get_map(self):
        return self.load()['overrides']

    def set_override(self, f, zone_id):
        key = f.get('identity_key') or func_identity_key(f)
        d = self.load()
        if not zone_id or zone_id == 'auto':
            d['overrides'].pop(key, None)
        else:
            if zone_id not in ZONE_BY_ID:
                raise ValueError('未知分区：%s' % zone_id)
            d['overrides'][key] = dict(
                zone=zone_id,
                func_no=f.get('func_no'),
                name=f['name'],
                sig=f.get('sig', ''),
                updated_at=time.strftime('%Y-%m-%d %H:%M:%S'),
            )
        d['version'] = 1
        d['updated_at'] = time.strftime('%Y-%m-%d %H:%M:%S')
        _atomic_write_json(self.path, d)
        return d['overrides'].get(key)


class VerificationLedger:
    """分级记录已完成重构及行为验证的函数清单；自身源码、依赖函数、EX 数据或编译器变化时自动标为 recheck。
    严禁把 partial_verified（局部分支通过）混入整函数已验统计。"""

    def __init__(self, path):
        self.path = path

    def load(self):
        try:
            with open(self.path, 'r', encoding='utf-8') as fh:
                d = json.load(fh)
            if isinstance(d, dict) and isinstance(d.get('records'), dict):
                return d
        except Exception:
            pass
        return dict(version=2, records={})

    def save(self, data):
        data['version'] = 2
        data['updated_at'] = time.strftime('%Y-%m-%d %H:%M:%S')
        _atomic_write_json(self.path, data)

    def get_status_detail(self, key, current_code_hash, data=None, env_ctx=None, dep_hash_resolver=None):
        """
        返回 (effective_status, record_dict_or_None, recheck_reasons)
        effective_status: '' | 'roundtrip_verified' | 'patch_verified' | 'scene_verified'
                          | 'partial_verified' | 'in_progress' | 'recheck'
        """
        d = data if data is not None else self.load()
        rec = d['records'].get(key)
        if not rec:
            return '', None, []
        st = normalize_verify_status(rec.get('status') or 'roundtrip_verified')
        reasons = []
        if st in (FULL_VERIFIED_STATUSES | {'partial_verified'}):
            if current_code_hash and rec.get('code_hash') and rec['code_hash'] != current_code_hash:
                reasons.append('自身源码已变')
            if env_ctx:
                cur_comp = env_ctx.get('compiler_sha') or ''
                if rec.get('base_sha') and 'base_sha' in env_ctx and not env_ctx['base_sha']:
                    reasons.append('基底 AIN 不可用')
                if rec.get('compiler_sha') and not cur_comp:
                    reasons.append('编译器缺失或不可读')
                elif cur_comp and rec.get('compiler_sha') and rec['compiler_sha'] != cur_comp:
                    reasons.append('编译器 (sys4c/sys4dc) 已变')
                cur_ex = env_ctx.get('ex_sha') or ''
                if rec.get('ex_sha') and not cur_ex:
                    reasons.append('EX 数据缺失或不可读')
                elif cur_ex and rec.get('ex_sha') and rec['ex_sha'] != cur_ex:
                    reasons.append('EX 数据 (Rance10EX.ex) 已变')
            dep_hashes = rec.get('dep_hashes')
            if dep_hash_resolver is not None and isinstance(dep_hashes, dict) and dep_hashes:
                for dep_key, dep_info in dep_hashes.items():
                    if isinstance(dep_info, dict):
                        exp_hash = dep_info.get('code_hash') or ''
                        dname = dep_info.get('name') or dep_key
                        dfno = dep_info.get('func_no')
                        dlabel = ('%s (FUNC %s)' % (dname, dfno)) if dfno is not None else dname
                    else:
                        exp_hash = str(dep_info or '')
                        dlabel = dep_key
                    cur_dep = dep_hash_resolver(dep_key)
                    if cur_dep is None:
                        reasons.append('依赖函数已移除: ' + dlabel)
                    elif exp_hash and cur_dep != exp_hash:
                        reasons.append('依赖函数已变: ' + dlabel)
            if reasons:
                return 'recheck', rec, reasons
        return st, rec, []

    def get_status(self, key, current_code_hash, data=None, env_ctx=None, dep_hash_resolver=None):
        st, rec, _ = self.get_status_detail(
            key, current_code_hash, data=data, env_ctx=env_ctx, dep_hash_resolver=dep_hash_resolver
        )
        return st, rec

    def annotate(self, f, note):
        # 不重新背书当前指纹，不删除显式依赖和用例版本。
        data = self.load()
        rec = data['records'].get(func_identity_key(f))
        if rec is not None:
            rec['note'] = str(note or '').strip()[:1200]
            rec['zone'] = f['zone']
            rec['edited_at'] = time.strftime('%Y-%m-%d %H:%M:%S')
            self.save(data)
        return rec

    def set_record(self, f, status, note, current_code_hash, base_sha='', evidence_path='',
                   ex_sha='', case_version='', compiler_sha='', dep_hashes=None, evidence_sha='', explicit_deps=None):
        key = func_identity_key(f)
        d = self.load()
        norm_st = normalize_verify_status(status)
        if norm_st and norm_st!='none' and norm_st not in ALL_RECORD_STATUSES:
            raise ValueError('无效的验证状态')
        if key in d['records']:
            d.setdefault('history',{}).setdefault(key,[]).append(d['records'][key])
        if not norm_st or norm_st == 'none':
            d['records'].pop(key, None)
            self.save(d)
            return None
        if norm_st not in ALL_RECORD_STATUSES:
            raise ValueError('无效的验证状态：%s' % status)
        rec = dict(
            key=key,
            func_no=f.get('func_no'),
            name=f['name'],
            sig=f.get('sig', ''),
            zone=f.get('zone', classify_function(f)),
            status=norm_st,
            code_hash=current_code_hash,
            note=(note or '').strip()[:1200],
            evidence_path=(evidence_path or '').strip(), evidence_sha=evidence_sha,
            explicit_deps=explicit_deps or [],
            base_sha=base_sha or '',
            ex_sha=ex_sha or '',
            compiler_sha=compiler_sha or '',
            dep_hashes=dep_hashes if isinstance(dep_hashes, dict) else {},
            case_version=(case_version or '').strip()[:80],
            updated_at=time.strftime('%Y-%m-%d %H:%M:%S'),
        )
        d['records'][key] = rec
        self.save(d)
        return rec
