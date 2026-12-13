# Rance10 JAF IDE（兰斯 10 JAF 源码浏览器与全闭环补丁编辑器 v2.1）

一个面向 **《兰斯 10》（System 4 / AIN v12）** 的 **100% 离线、VS Code 级本地 Web IDE 与增量补丁编译器**。配合扩展版 `sys4lang`（AIN v12 分支），支持将 `Rance10.ain` 全量无损反编译为高级 JAF 源码（**31,535 函数 0 stub / 0 fail**），并提供 **10 大工程分区**、单独剧情工程与 `patches/story/` 独立补丁、重构与行为验证台账、链式自动补全、参数提示、悬停与跨分区定义跳转、自定义 `struct`/`class`/`enum`/`delegate`、追加全局变量、VM 安全门校验及 `out.jam` 写回闭环。

> **双启动模式**：
> - **默认只读安全模式（`JAF编辑器.bat`）**：仅浏览、工程分区检索、IDE 智能导航、验证台账登记与纯注释保存，绝不改动 `Rance10.ain` 或 `out.jam`，适合查阅原版与各 MOD 脚本。
> - **安全可编辑模式（`JAF编辑器-编辑模式.bat` 或 `JAF_EDITOR_WRITE=1`）**：解锁代码补丁、剧情独立补丁、新建声明补丁、一键「检查全部 / 检查剧情」、VM & 类型表安全门构建、部署与「写回 `out.jam`」闭环。

---

## v2.1 新增与核心特性

### 1. 10 大工程分区 & 独立剧情视角（`workspace_zones.py`）
- **全库 100% 自动归类至 10 大工程分区**：⭐ MOD 新增函数、⚔️ 战斗系统、🎴 卡牌与技能、🛡️ 支援与状态、👑 BOSS 机制、🗺️ 任务与地图、🖥️ UI 与界面、⚙️ 引擎与公共库、📖 剧情脚本、🔧 调试与开发工具。
- **默认搜索排除剧情脚本与调试工具**：左栏顶部一键切换 **🧭 核心 / 📖 剧情工程 / 🌐 全库** 视角；核心模式下函数名与全文代码搜索自动排除海量剧情脚本与内置编辑器噪音，并在结果末尾提示排除数量，点一下即可临时包含。
- **单独打开剧情工程 + 独立剧情补丁**：切到「📖 剧情工程」后仅聚焦剧情脚本，修改保存时独立存入 `patches/story/`；支持点「检查剧情」独立编译检查剧情分区补丁；构建时自动合并核心与剧情全部分区补丁至单一 `Rance10.ain`，写回 `out.jam` 时自动保留子目录归档。
- **无障碍跨分区跳转**：任意视角下 `F12` / `Ctrl+点击` / `Ctrl+P` 均可直达目标分区函数，点击顶部函数栏分区徽标可在左侧定位对应分区。

### 2. 重构与行为验证台账（`verified.json`）
- 编辑器函数栏内置 **「验证记录」** 面板，按函数稳定身份指纹登记「✅ 已完成重构及行为验证 / ⏳ 进行中」及实机测试备注；左侧「分区」面板提供「全部 / 差异 / 待验差异 / 已验证 / 已补丁」筛选与全库验证进度条。
- 当基底或补丁代码发生变化时，对应记录自动切换为 **「⚠ 代码已变·需复验」**，避免陈旧验证结论误导后续开发。

### 3. Phase 1 安全加固与反编译精准度升级
- **外部 AIN 变更门禁 & 防静默覆盖**：状态轮询不再静默切换 `clean.ain`；外部流程修改 `Rance10.ain` 或 `out.jam` 后，自动拦截写入/构建/部署/写回并强制显式刷新，同时校验旧浏览器标签页版本与构建快照指纹。
- **0 冲突补丁文件名 & 归属校验**：已有函数补丁改用 `可读前缀__id_<24位SHA256(name+sig_key+sig_ord)>` 消除 141 组符号折叠撞名（仍兼容读取旧命名补丁），保存/还原时核验签名与归属。
- **按 `FUNC` 编号消除同名往返误标**：`sys4c` 支持 `SYS4C_COMPARE_INDEX`，将往返差异精确绑定至唯一 `FUNC` 编号（彻底消除 44 处同名重载串红）。
- **浮点除法反编译修复**：`sys4dc` 在 AIN v11+ 对 `a / float(b)` 保留分母转换，修复直接重编退化为整数除法 `DIV` 的语义错误。

### 4. VS Code 级 100% 离线 IDE + AIN v12 完整声明与写回闭环
- **全离线 IDE（`ide_symbols.py` + CodeMirror 5.65.16）**：Dark+/Light+ 双主题、多标签草稿、全库链式类型推导自动补全、参数提示、悬停卡片、`Ctrl+P` / `Ctrl+Shift+P` / `Ctrl+Shift+O`、右侧大纲/字节码/对比基底/类型检视器与列区间红波浪线诊断。
- **完整 AIN v12 声明能力**：`const`/非 `const` 成对重载定向编辑、新建自定义 `struct`/`class`/`enum`/`delegate`、已有函数新增重载、末尾追加全局变量（链式保留 `FUNC 0`），严禁修改既有类成员以保护旧存档。
- **VM & 类型表安全门 + `out.jam` 写回闭环**：`aincheck.py` + `writeback_outjam.py` 两遍 `alice` 确定性重建校验、自动归档补丁与刷新工程。

---

## 快速使用（Windows Release 预编译包）

1. 环境要求：Windows 64 位 + **Python 3.10+**（安装时勾选 `Add Python to PATH`，零第三方 pip 依赖，100% 离线可用）。
2. 从 Releases 下载 `Rance10-JAF-Editor-v2.1-win64.zip`，解压后将全部内容放入《兰斯 10》游戏根目录（与 `Rance10.ain` 同级）。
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
│   ├── server.py              # HTTP 服务、工程索引、GBK<->SJIS 映射、补丁管理与编译/写回调度
│   ├── workspace_zones.py     # 10 大工程分区分类器与重构行为验证台账（verified.json）
│   ├── ide_symbols.py         # 全库静态符号表与链式类型推理引擎（含新补丁实时叠加）
│   ├── aincheck.py            # AIN v12 字节码与类型表（GLOB/STRT/ENUM/DELG/FNCT）安全门
│   ├── writeback_outjam.py    # out.jam 写回、标签重映射与两遍 alice 确定性重建闭环
│   ├── ainstr.py              # AIN v12 字符串层 GBK <-> SJIS 映射与段长回填工具
│   ├── jam_normalize.py       # 反汇编结构规整（早退死 lambda / 宿主内嵌非 lambda 函数）
│   ├── index.html             # VS Code 级离线 IDE 前端（Dark+/Light+ 双主题 + 工程分区 UI）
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
