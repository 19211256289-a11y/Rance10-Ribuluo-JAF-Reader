# Rance10 JAF IDE（兰斯 10 JAF 源码浏览器与全闭环补丁编辑器 v2.2）

一个面向 **《兰斯 10》（System 4 / AIN v12）** 的 **100% 离线、VS Code 级本地 Web IDE 与增量补丁编译器**。配合扩展版 `sys4lang`（AIN v12 分支），支持将 `Rance10.ain` 全量无损反编译为高级 JAF 源码（**31,535 函数 0 stub / 0 fail**），并提供 **10 大工程分区**、单独剧情工程与 `patches/story/` 独立补丁、**分级行为验证台账与严格报告校验**、**依赖/EX/编译器全链路自动复验**、人工分区持久化、链式自动补全、参数提示、悬停与跨分区定义跳转、自定义 `struct`/`class`/`enum`/`delegate`、追加全局变量、VM 安全门校验及 `out.jam` 写回闭环。

> **双启动模式**：
> - **默认只读安全模式（`JAF编辑器.bat`）**：仅浏览、工程分区检索、IDE 智能导航、验证台账登记与纯注释保存，绝不改动 `Rance10.ain` 或 `out.jam`，适合查阅原版与各 MOD 脚本。
> - **安全可编辑模式（`JAF编辑器-编辑模式.bat` 或 `JAF_EDITOR_WRITE=1`）**：解锁代码补丁、剧情独立补丁、新建声明补丁、一键「检查全部 / 检查剧情」、VM & 类型表安全门构建、部署与「写回 `out.jam`」闭环。

---

## v2.2 新增与核心特性

### 1. 分级行为验证台账 & 严格后端报告校验（`workspace_zones.py` + `server.py`）
- **五级行为验证状态**：区分「`原样重编通过` (`roundtrip_verified`) / `候选补丁通过` (`patch_verified`) / `场景通过` (`scene_verified`) / `局部分支通过` (`partial_verified`) / `重构/验证进行中` (`in_progress`)」。
  - 严禁将 `partial_verified`（例如仅拆分验证大型函数的首段分支）混入整函数已验统计；左侧分区统计与进度条独立展示差异、整函数已验、局部分支与需复验数量。
- **严格报告证明与防误操作**：
  - 弹窗默认仅更新备注与人工分区，不能通过改备注绕过复验；登记通过状态时必须明确确认并提供相对游戏根目录的实机验证 JSON 报告路径。
  - 后端自动核验报告的环境指纹（`clean.ain` / `Rance10EX.ex` / `sys4c` / `sys4dc`）、源码哈希、目标替换记录、测试输出与验证范围（拒绝旧证据、负样本、错目标及局部冒充整函数），并在台账中保留验证历史。

### 2. 依赖、EX 与编译器全链路自动复验（`recheck`）
- 除检测函数自身源码变化外，登记时自动结合 **AIN v12 字节码 `CALLFUNC`/方法号与源码成员符号** 抽取直接依赖（支持同名成对属性 getter 与 `deps` 手工补充），并同步锁定 `Rance10EX.ex` 与 `sys4c`/`sys4dc` 编译器组合指纹。
- 任一自身源码、直接依赖函数、EX 表或编译器变更（或缺失）时，台账自动切为 **「⚠ 已失效·需复验」**，鼠标悬停即可查看具体失效原因。

### 3. 人工分区持久化 & 双向跨区补丁安全管理
- **人工分区归属（`zone_overrides.json`）**：按 24 位稳定身份键持久化人工指定分区，新增剧情函数写回 `out.jam` 并刷新工程后自动保留剧情分区，不再漂移到其他分区。
- **双向跨区查重与安全还原**：补丁查找、读取、保存、构建与还原统一扫描 `patches/` 与 `patches/story/` 按身份键匹配；发现重复归属或无法归属的文件时自动阻止写入/删除/构建，还原后复查磁盘状态确保与干净基底逐字节一致。

### 4. 10 大工程分区、独立剧情工程 & VS Code 级 100% 离线 IDE
- **10 大工程分区**：⭐ MOD 新增函数、⚔️ 战斗系统、🎴 卡牌与技能、🛡️ 支援与状态、👑 BOSS 机制、🗺️ 任务与地图、🖥️ UI 与界面、⚙️ 引擎与公共库、📖 剧情脚本、🔧 调试与开发工具；支持一键切换 **🧭 核心 / 📖 剧情工程 / 🌐 全库** 视角，核心搜索默认排除剧情与调试工具。
- **全离线 IDE（`ide_symbols.py` + CodeMirror 5.65.16）**：Dark+/Light+ 双主题、多标签草稿、全库链式类型推导自动补全、参数提示、悬停卡片、`Ctrl+P` / `Ctrl+Shift+P` / `Ctrl+Shift+O`、跨分区 `F12` / `Shift+F12`、右侧大纲/字节码/对比基底/类型检视器与列区间红波浪线诊断。
- **完整 AIN v12 声明与写回闭环**：支持 `const`/非 `const` 成对重载定向编辑、新建自定义 `struct`/`class`/`enum`/`delegate`、新增重载、末尾追加全局变量、浮点除法反编译修复、`SYS4C_COMPARE_INDEX` 消除同名往返误标、外部 AIN 变更门禁、VM & 类型表安全门（`aincheck.py`）与两遍 `alice` 确定性重建写回（`writeback_outjam.py`）。

---

## 快速使用（Windows Release 预编译包）

1. 环境要求：Windows 64 位 + **Python 3.10+**（安装时勾选 `Add Python to PATH`，零第三方 pip 依赖，100% 离线可用）。
2. 从 Releases 下载 `Rance10-JAF-Editor-v2.2-win64.zip`，解压后将全部内容放入《兰斯 10》游戏根目录（与 `Rance10.ain` 同级）。
   - 若目录已有 `alice-tools-0.10.0`，请保留自己的 `out.jam` 等文件，仅需确保其中存在 `alice.exe`（v0.10.0）。
3. 启动方式：
   - 日常只读查阅：双击 **`JAF编辑器.bat`**；
   - MOD 开发编辑：双击 **`JAF编辑器-编辑模式.bat`**。
   - 仅监听本机 `http://127.0.0.1:8790/`，关闭黑框即停止服务。
4. 首次打开点击右上角 **「刷新工程」** 反编译当前 `Rance10.ain`（约 1~2 分钟，含往返校验），之后即可秒开使用。

---

## 从源码构建（开发者指南）

仓库目录结构：

```text
├── JAF编辑器.bat              # Windows 一键启动（默认只读模式）
├── JAF编辑器-编辑模式.bat      # Windows 一键启动（安全可编辑模式 JAF_EDITOR_WRITE=1）
├── LICENSE                    # GNU GPL v2.0
├── jaf-editor/                # 本地 Web IDE（纯 Python 标准库 + 单页 HTML + 本地 CodeMirror 5）
│   ├── server.py              # HTTP 服务、工程索引、GBK<->SJIS 映射、双向补丁校验、严格报告核验与编译写回调度
│   ├── workspace_zones.py     # 10 大工程分区、人工分区持久化（zone_overrides.json）与分级行为验证台账（verified.json）
│   ├── ide_symbols.py         # 全库静态符号表与链式类型推理引擎（含新补丁实时叠加）
│   ├── aincheck.py            # AIN v12 字节码与类型表（GLOB/STRT/ENUM/DELG/FNCT）安全门
│   ├── writeback_outjam.py    # out.jam 写回、标签重映射与两遍 alice 确定性重建闭环
│   ├── ainstr.py              # AIN v12 字符串层 GBK <-> SJIS 映射与段长回填工具
│   ├── jam_normalize.py       # 反汇编结构规整（早退死 lambda / 宿主内嵌非 lambda 函数）
│   ├── index.html             # VS Code 级离线 IDE 前端（Dark+/Light+ 双主题 + 分区与分级台账 UI）
│   ├── JAF语法速查.md          # Rance 10 / AIN v12 JAF 语法速查
│   └── vendor/codemirror/     # CodeMirror 5.65.16 离线资源（MIT）
├── sys4lang/                  # 扩展版 sys4lang（OCaml，支持 AIN v12 补丁与反编译）
│   └── V12_NOTES.md           # AIN v12 编译器/反编译器技术笔记
└── licenses/                  # 第三方开源许可说明
```

### 构建 `sys4c` 与 `sys4dc`

1. 安装 OCaml 5.x + `opam` + `dune`：
   ```sh
   cd sys4lang
   opam install . --deps-only --with-test
   dune build
   dune runtest
   ```
2. 将 `sys4lang/_build/default/bin/sys4c.exe` 与 `sys4dc.exe`（及对应 MinGW DLL）放入 `jaf-editor/bin/`。
3. 将未修改的 [alice-tools 0.10.0](https://github.com/nunuhara/alice-tools) 放入游戏根目录的 `alice-tools-0.10.0/`。

---

## 许可证与致谢

- 本项目遵循 **GNU General Public License v2.0**，详见 [LICENSE](LICENSE) 与 [licenses/THIRD_PARTY_NOTICES.md](licenses/THIRD_PARTY_NOTICES.md)。
- 衷心感谢上游项目 [kichikuou/sys4lang](https://github.com/kichikuou/sys4lang)、[nunuhara/alice-tools](https://github.com/nunuhara/alice-tools) 与 [CodeMirror](https://codemirror.net/) 的开源贡献。
- 本工具不包含任何游戏本体文件、资源或存档数据，仅供学习、研究与社区交流使用。
