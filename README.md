# Rance10 JAF IDE（兰斯 10 JAF 源码浏览器与全闭环补丁编辑器 v2.0）

一个面向 **《兰斯 10》（System 4 / AIN v12）** 的 **100% 离线、VS Code 级本地 Web IDE 与增量补丁编译器**。配合扩展版 `sys4lang`（AIN v12 分支），支持将 `Rance10.ain` 全量无损反编译为高级 JAF 源码（**31,535 函数 0 stub / 0 fail**），并提供链式自动补全、参数提示、悬停与定义跳转、自定义 `struct`/`class`/`enum`/`delegate`、追加全局变量、VM 安全门校验及 `out.jam` 写回闭环。

> **双启动模式**：
> - **默认只读安全模式（`JAF编辑器.bat`）**：仅浏览、全文检索、IDE 智能导航与纯注释保存，绝不改动 `Rance10.ain` 或 `out.jam`，适合查阅原版与各 MOD 脚本。
> - **安全可编辑模式（`JAF编辑器-编辑模式.bat` 或 `JAF_EDITOR_WRITE=1`）**：解锁代码补丁、新建声明补丁、一键「检查全部」、VM & 类型表安全门构建、部署与「写回 `out.jam`」闭环。

---

## v2.0 核心特性

### 1. VS Code 级 100% 离线 IDE（`ide_symbols.py` + 本地 CodeMirror 5.65.16）
- **VS Code Dark+ / Light+ 双主题**与自定义 `text/x-jaf` 语法高亮，右上角一键切换。
- **多标签编辑与历史导航**：支持同时打开多个函数并保留各自未保存草稿、光标与滚动位置（属性读写清晰显示 `Hp::get` / `HpMax::get`）；支持 `Alt+←/→` 跳转历史后退/前进。
- **全库静态符号表与链式类型推理（~500ms 建表）**：索引全库 `1,137` 类/接口、`131` 枚举、`471` 委托、`399` 全局变量、`36` HLL 库与 `31,535` 函数（兼容全角/中文标识符），支持 `this.`、局部变量与 `foreach` 变量推导、链式成员/方法补全（如 `g_battleContext.GetPlayer(1).BadConditions.`）、`::` 枚举/HLL 补全、`Ctrl+Space` 手动触发与引号感知参数签名提示；新建补丁中声明的自定义类型与全局变量实时叠加进补全与检视器。
- **悬停、跳定义、查引用与右侧检视**：悬停浮窗展示完整签名并可一键跳定义/查引用/看类型；`F12` / `Ctrl+点击` 跳定义（多重载弹出选择器）或在右侧「**类型**」面板查看类/枚举/HLL 全部成员与属性；`Shift+F12` 全库查引用。
- **Quick Open & 命令面板**：`Ctrl+P` 全局模糊搜类/枚举/HLL 与全部函数，`Ctrl+Shift+P`（`>`）命令面板，`Ctrl+Shift+O`（`@`）函数大纲快跳，`:行号` 跳行。
- **精确词元级诊断与一键「检查全部」**：编译器报错自动标出精确列区间红色波浪线 + 行内报错条，汇总至底部「问题」面板点击直达；支持 `Ctrl+/`、`Alt+↑/↓`、`Ctrl+Shift+K`、`Ctrl+D`、自动配对括号/引号。

### 2. 全库 0 stub / 0 fail + 完整声明能力（`sys4lang/` AIN v12 分支）
- **全库反编译与编译零死角**：补齐非紧邻落点 `DG_CALL` 控制流、泛型 `Array.*` 返回类型特化与顶级溢出临时变量提升，实测《兰斯 10》全库 **31,535 函数 0 无法反编译、0 暂不支持编译**。
- **`const` / 非 `const` 成对重载定向编辑**：新增 `sys4c patch --source-ordinal FILE=N`，全库 3,569 对同名同参方法均支持独立或同时定向修改。
- **自定义数据结构与新重载**：
  - 支持新建自定义 `struct` / `class`（含成员变量默认初始值、定长数组成员 `array@T a[N]`、无参/带参构造函数、析构函数与类内/类外/重载方法，自动生成 AIN v12 `S@0` / `S@2` 并无损反编译往返）；
  - 支持新建命名 `enum`（写入 `ENUM` 表并自动生成 `<Enum>@String` 字节码函数，同时支持运行期转串与 `sys4dc` 无损反编译恢复）与新 `delegate`；
  - 支持末尾追加全局变量（标量/字符串/数组/自定义结构体与枚举，原样链式保留 `FUNC 0`）、纯类型/全局/常量补丁、已有函数新参数重载及跨补丁重名预检；
  - **旧存档保护护栏**：保存预检与安全门均严格禁止修改游戏既有类的成员变量、构造或析构函数，防止破坏旧存档反序列化布局。

### 3. VM & 类型表安全门 + `out.jam` 写回全闭环
- **构建后安全门（`aincheck.py`）**：部署前自动核验原代码段逐字节未改动、追加字节码完整可解码、0 禁用指令（`SH_*`/`LI_*`/`ITOLI`/`I_STRING`/`FTOS`）、所有跳转/跳转表/调用/`NEW` 不越界，以及 `GLOB`/`STRT`/`ENUM`/`DELG`/`FNCT` 严格仅末尾追加且既有类布局零改动。
- **基底冲突检测 & 右侧逐行 Diff**：自动追踪代码补丁对应的基底指纹，外部 `out.jam` 更新导致冲突时标红拦截并提供右侧「对比基底」逐行 Diff 辅助合并。
- **一键写回 `out.jam` 闭环（`writeback_outjam.py`）**：写回前校验 `out.jam` 与 `clean.ain` 同步 → 原位替换改动函数 / 末尾追加新函数并重映射标签（兼容纯类型元数据补丁）→ `alice` 两遍确定性重建 + `aincheck.check_rebuilt_ain` 复核 → 原子同步 `out.jam` 与 `Rance10.ain` → 归档已写回补丁（保留纯注释补丁）→ 更新 `clean.ain` 并自动刷新工程。

---

## 快速使用（Windows Release 预编译包）

1. 环境要求：Windows 64 位 + **Python 3.10+**（安装时勾选 `Add Python to PATH`，零第三方 pip 依赖，100% 离线可用）。
2. 从 Releases 下载 `Rance10-JAF-Editor-v2.0-win64.zip`，解压后将全部内容放入《兰斯 10》游戏根目录（与 `Rance10.ain` 同级）。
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
│   ├── ide_symbols.py         # 全库静态符号表与链式类型推理引擎（含新补丁实时叠加）
│   ├── aincheck.py            # AIN v12 字节码与类型表（GLOB/STRT/ENUM/DELG/FNCT）安全门
│   ├── writeback_outjam.py    # out.jam 写回、标签重映射与两遍 alice 确定性重建闭环
│   ├── ainstr.py              # AIN v12 字符串层 GBK <-> SJIS 映射与段长回填工具
│   ├── jam_normalize.py       # 反汇编结构规整（早退死 lambda / 宿主内嵌非 lambda 函数）
│   ├── index.html             # VS Code 级离线 IDE 前端（Dark+/Light+ 双主题）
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
