# 复核 R9

工程采用 Lean 4.19.0 与 Mathlib v4.19.0。原稿未修改。

## 常规复核（已安装 elan/Lake）

在本 ZIP 解压后的根目录运行：

```bash
lake update
lake exe cache get
lake build
lake env lean -s 131072 -t 0 Audit.lean
lake env lean -s 131072 -t 0 AuditEnvironment.lean
```

这组命令使用源代码重新建立工程。依赖下载需要网络，Mathlib 版本保持固定。Audit.lean 会逐声明显示其公理依赖；AuditEnvironment.lean 检查进入聚合环境的所有安全项目常量，对意外依赖主动报错。

已保存的复核日志：

- `build-R9.log`：本次核验环境使用官方 Lean 和固定 Mathlib 缓存，增量编译新增源码及聚合入口的记录。
- `kernel-check.log`：累计显式命名声明逐项审计。
- `environment-audit.log`：本次完整聚合安全常量依赖审计。
- `SHA256SUMS`：源工程与日志校验清单；Linux/macOS 可用 `sha256sum -c SHA256SUMS`，Windows 可用相应哈希工具逐项校验。

`compile-av.sh` 是本次云端已预配置环境的辅助脚本，不是常规本地安装脚本。一般用户使用上面的 Lake 方式。原始 TeX 文稿、覆盖说明和历史版本记录全部保留。

0 sorry 和无自定义公理并不消除 Lean 定理本身明示的数学来源假设；查看 `R9_SOURCE_MAP_CN.md` 以及最终定理源声明以精确确认边界。

若只想复查主定理及 Appendix 的八个最终声明，可执行：

```bash
lake env lean -s 131072 -t 0 AuditMain.lean
lake env lean -s 131072 -t 0 CheckMain.lean
```

前者的直接审计记录为 `main-kernel-check.log`；后者将定理的完整参数与结论输出，已保存于 `main-theorem-signatures.log`。
