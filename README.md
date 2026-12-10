# Rance10 日不落 JAF Reader（兰斯 10 JAF 源码浏览器 / 编辑器）

一个面向 **《兰斯 10》（System 4 / AIN v12）** 的本地离线网页工具，配合扩展后的 `sys4lang`（AIN v12 分支），可将 `Rance10.ain` 反编译为接近 C 语言的 JAF 高级源码，提供全文检索、类树浏览、大纲折叠、汇编对照与本地注释功能。

> **默认运行模式：只读浏览模式（Safe Read-Only Mode）**
> 本项目当前默认以**只读浏览 / 检索 / 注释模式**启动——已锁定「构建」「部署到游戏」「新建函数」与代码修改保存，不会改动游戏目录中的 `Rance10.ain` 或既有 `out.jam` 工作流，可放心用于查阅原版与各 MOD 的脚本逻辑。
> 如需研究或参与实验性补丁编译功能，可通过环境变量 `JAF_EDITOR_WRITE=1` 解锁写入（详见下方说明）。

---

## 核心特性

- **零第三方 Python 依赖 + 100% 离线可用**：后端仅使用 Python 3.10+ 标准库；前端已内置 CodeMirror 5.65.16，无需外网 CDN。
- **GBK ↔ Shift_JIS 透明字符映射（`ainstr.py`）**：将汉化版 `Rance10.ain` 中的 GBK 中文字符无损映射到 JIS 汉字池供 `sys4dc/sys4c` 处理，再透明还原为 UTF-8 中文显示，不损失字符。
- **3.1 万+ 函数秒级检索**：
  - 支持函数名即时过滤、按类/命名空间分组浏览；
  - 支持跨全工程多词/带引号短语的代码内容与注释全文搜索，点击命中行直接跳转高亮；
  - 右侧支持「大纲」（分支/标签/注释导航 + 一键折叠）与「字节码」（优先读取 `alice-tools-0.10.0/out.jam`，不存在时自动按需从当前 AIN 反汇编对照）。
- **本地注释补丁（不修改游戏代码）**：在源码里添加 `//` 或 `/* */` 注释后保存为纯注释文件（`jaf-editor/patches/*.jaf`），重新反编译后自动保留；若原函数变动则提示过期。
- **往返一致性标注**：刷新工程时自动用 `sys4c` 验证每个函数原样重编译是否与基底字节码等价，并在界面标记状态。
- **内置 `sys4lang` AIN v12 源码（`sys4lang/`）**：完整开源了扩展后的 OCaml 编译器/反编译器改动（解析 `interface`/`implements`/属性访问器/lambda/`foreach`/`?.`/`??`/泛型模板名等 AIN v12 语法及代码生成）。

---

## 快速使用（Windows Release 预编译包）

1. 需要 Windows 与 **Python 3.10+**（安装时勾选 `Add Python to PATH`，无需安装任何 pip 包）。
2. 从 Releases 下载 `Rance10-JAF-Editor-v1.0-readonly-win64.zip`，解压后将里面的全部文件（`JAF编辑器.bat`、`jaf-editor\`、`alice-tools-0.10.0\` 等）放入《兰斯 10》游戏根目录（与 `Rance10.ain` 同级）。
   - 若目录中已有 `alice-tools-0.10.0`，请自行备份或仅保留现有工具目录中的 `alice.exe`（v0.10.0）。
3. 双击游戏根目录的 **`JAF编辑器.bat`**，等待本地服务启动后自动打开 `http://127.0.0.1:8790/`（仅监听 `127.0.0.1`）。
4. 首次打开请点击右上角 **「刷新工程」**，工具会复制一份 `Rance10.ain` 到 `jaf-editor/work/clean.ain` 并反编译（约 1~2 分钟，含往返校验）。之后即可秒开浏览、搜索和写注释。

---

## 从源码构建（开发者指南）

仓库目录结构：

```text
├── JAF编辑器.bat            # Windows 一键启动脚本
├── LICENSE                  # GNU GPL v2.0
├── jaf-editor/              # 本地 Web 编辑器（Python + 单页 HTML + 本地 CodeMirror 5）
│   ├── server.py            # HTTP 服务、工程索引、字符映射、只读锁与按需汇编对照
│   ├── index.html           # 前端界面
│   ├── ainstr.py            # AIN v12 字符串层 GBK <-> SJIS 映射与段长回填工具
│   ├── jam_normalize.py     # 反汇编结构规整（处理宿主函数内嵌非 lambda 函数等）
│   ├── JAF语法速查.md        # Rance 10 / AIN v12 JAF 语法参考
│   └── vendor/codemirror/   # CodeMirror 5.65.16 离线资源
├── sys4lang/                # 修改版 sys4lang（OCaml，支持 AIN v12）
│   └── V12_NOTES.md         # AIN v12 编译器/反编译器技术笔记
└── licenses/                # 第三方开源许可说明
```

### 构建 `sys4c` 与 `sys4dc`

1. 安装 OCaml 5.x + `opam` + `dune`（Windows 推荐通过 winget 安装 `OCaml.opam`）：
   ```sh
   cd sys4lang
   opam install . --deps-only --with-test
   dune build
   ```
2. 将构建产物 `sys4lang/_build/default/bin/sys4c.exe` 与 `sys4dc.exe`（及对应 MinGW DLL）放入 `jaf-editor/bin/`。
3. 将未修改的 [alice-tools 0.10.0](https://github.com/nunuhara/alice-tools)（`alice.exe` 及运行库）放入游戏根目录的 `alice-tools-0.10.0/`。

---

## 实验性写入模式与已知限制（致开发者）

本项目包含完整的 `sys4c patch` 补丁编译、构建与部署链路，但默认锁定为只读模式，原因及边界如下：

1. **如何解锁实验性写入**：启动前设置环境变量 `JAF_EDITOR_WRITE=1`（例如在命令行执行 `set JAF_EDITOR_WRITE=1 && python server.py 8790`），即可显示「新建函数」「构建」「部署到游戏」按钮。
2. **严禁批量重编整个 AIN（重要）**：反编译 → 重编译的往返验证只能验证工具自洽，**不能证明复杂手写字节码的运行时语义完全等价**。实测对数百个手写 MOD 函数做全量重编曾引发游戏内战斗报错。若使用写入模式，**仅建议修改个别标有「往返验证通过」的函数**，且务必备份存档并在游戏内实测。
3. **与 `out.jam` 工作流并存说明**：补丁构建会将修改后的函数体追加到 AIN 代码段末尾，不会自动写回 `alice-tools-0.10.0/out.jam`；若与手工 `out.jam` 流程混用，需自行同步，否则会互相覆盖。
4. **编译器当前已知边界**：
   - AIN v11+ 补丁模式暂不支持新增全局变量或给已有类新增成员变量（常量 `const` 与给已有类追加方法可编译，新增函数仍属实验性）；
   - 同名同参数的 `const` / 非 `const` 成对重载目前只能定位修改第一个；
   - 新写入字符串的字符必须可被 GBK 编码（检查阶段会提前拦截）。

欢迎对 AIN v12 编译器/反编译器或编辑器体验感兴趣的开发者提交 Issue / PR！

---

## 许可证与致谢

- 本项目遵循 **GNU General Public License v2.0**，详见 [LICENSE](LICENSE) 与 [licenses/THIRD_PARTY_NOTICES.md](licenses/THIRD_PARTY_NOTICES.md)。
- 衷心感谢上游项目 [kichikuou/sys4lang](https://github.com/kichikuou/sys4lang)、[nunuhara/alice-tools](https://github.com/nunuhara/alice-tools) 与 [CodeMirror](https://codemirror.net/) 的开源贡献。
- 本工具不包含任何游戏本体文件，仅供学习、研究与社区交流使用。
