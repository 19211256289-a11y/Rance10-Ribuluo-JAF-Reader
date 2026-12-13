# Third-Party Licenses & Notices

本项目基于并集成以下开源组件，整体以 **GNU General Public License v2.0 (GPL-2.0)** 发布（见 `GPL-2.0.txt`）：

1. **sys4lang（AIN v12 扩展分支）**
   - 上游项目：https://github.com/kichikuou/sys4lang
   - 许可证：GPL-2.0
   - 说明：在原版 `sys4lang` 基础上扩展了 System 4 AIN v12（《兰斯 10》）语法解析、类型分析、代码生成、反编译（含浮点除法分母转换保留修复）、增量补丁（支持追加全局变量、新建自定义 `struct`/`class`/`enum`/`delegate`、新增重载、`--source-ordinal` 同名成对重载定向编辑）与按 FUNC 编号精确绑定的往返校验（`SYS4C_COMPARE_INDEX`）。对应完整修改源码位于仓库 `sys4lang/` 目录（Windows Release 压缩包中随附于 `licenses/sys4lang-v12-src.tar.gz`）。

2. **alice-tools 0.10.0**（仅包含于 Windows Release 压缩包）
   - 上游项目：https://github.com/nunuhara/alice-tools
   - 许可证：GPL-2.0
   - 说明：未作修改的 `alice.exe` v0.10.0，用于 AIN 汇编/反汇编与写回确定性重建。

3. **CodeMirror 5.65.16**
   - 上游项目：https://github.com/codemirror/codemirror5
   - 许可证：MIT License（见 `CodeMirror-MIT.txt`）
   - 说明：本地内置于 `jaf-editor/vendor/codemirror/`，确保工具 100% 离线运行。

4. **MinGW-w64 / zlib / libiconv / 图像运行库 DLL**（仅包含于 Windows Release 压缩包）
   - `libgcc_s_seh-1.dll`、`libwinpthread-1.dll`、`zlib1.dll`、`libiconv-2.dll`、`libpng16-16.dll`、`libturbojpeg.dll`、`libwebp-7.dll`，均按各自原开源许可证分发。

## 免责声明
本工具为非官方粉丝开源项目，与 AliceSoft 无任何关联。仓库与发布包中**不包含任何游戏本体文件、资源、剧本或存档数据**；《兰斯 10》相关版权归原著作权人所有。
