# R9 远程复现与 Lean Kernel Audit 报告

## 结论

**GitHub Actions 远程构建及配置的四项 Lean 审计全部通过。**

本报告记录的是一次在 GitHub 托管 Linux runner 上，从仓库检出、安装固定 Lean 工具链、解析依赖、完整构建，到逐项声明审计、全环境依赖审计和八个最终定理检查的完整运行。

## 运行身份

| 项目 | 记录 |
|---|---|
| 仓库 | [jshemail12345-debug/TypeA_AV_Lean_R9](https://github.com/jshemail12345-debug/TypeA_AV_Lean_R9) |
| Workflow | `Lean build and kernel audit` |
| Run | [#2 — 完整运行记录](https://github.com/jshemail12345-debug/TypeA_AV_Lean_R9/actions/runs/51728545017) |
| 受检代码提交 | `dea977ba9803355a4e21f482f9be01cb6b6fe2c3` |
| 分支 | `main` |
| 工具链 | Lean `leanprover/lean4:v4.19.0` |
| Lake | `5.0.0-6caaee8`（与 Lean 4.19.0 配套） |
| Mathlib | `v4.19.0`（`lakefile.toml` 固定版本） |
| Runner | GitHub-hosted Ubuntu 26.04 |

运行时间（UTC）：

- 开始：2026-12-25 05:00:44
- 结束：2026-12-25 05:47:51
- 总耗时：约 47 分 07 秒

各主要步骤的实际时间：

| 步骤 | 开始（UTC） | 结束（UTC） | 用时 |
|---|---:|---:|---:|
| 依赖初始化（Elan、工具链、`lake update`） | 05:00:54 | 05:02:26 | 1 分 32 秒 |
| Lean Action、Mathlib 缓存与 `lake build` | 05:02:26 | 05:12:32 | 10 分 06 秒 |
| 5,318 项命名声明审计 | 05:12:32 | 05:47:13 | 34 分 41 秒 |
| 全环境依赖审计 | 05:47:13 | 05:47:21 | 8 秒 |
| 八个最终定理公理审计 | 05:47:21 | 05:47:46 | 25 秒 |
| 八个最终定理签名输出 | 05:47:46 | 05:47:48 | 2 秒 |

GitHub 对该 workflow run 和 job 均返回 `status=completed`、`conclusion=success`。所有配置步骤均完成，没有命令错误。

## 实际执行的检查

在干净 runner 中检出受检提交后，工作流按 `lean-toolchain` 安装 Lean，并先运行 `lake update` 生成依赖清单；随后使用 Mathlib 缓存并构建项目。其后执行：

```bash
lake env lean -s 131072 -t 0 Audit.lean
lake env lean -s 131072 -t 0 AuditEnvironment.lean
lake env lean -s 131072 -t 0 AuditMain.lean
lake env lean -s 131072 -t 0 CheckMain.lean
```

### 1. 完整项目构建

- `lean-action` 的构建步骤成功完成。
- 聚合项目入口与 `AVCheck` 库通过本次远程构建。
- 本项结果对应受检提交 `dea977b...`，不是仅引用历史 `build-R9.log`。

### 2. 逐项命名声明审计

对 `Audit.lean` 中 5,318 条 `#print axioms` 命令逐项运行，实际输出统计为：

| 结果类型 | 数量 |
|---|---:|
| 报告了公理依赖的声明 | 5,221 |
| 不依赖任何公理的声明 | 97 |
| 合计 | **5,318** |

对全部输出解析后，出现的公理名称只有：

- `propext`
- `Classical.choice`
- `Quot.sound`

没有发现其他自定义公理或意外公理依赖。审计命令自身成功退出。

### 3. 全环境安全项目常量审计

`AuditEnvironment.lean` 在聚合 Lean 环境中扫描项目安全常量，实际输出为：

- 项目模块：**148**
- 被扫描的安全项目常量：**9,308**
- 依赖公理：`propext`、`Quot.sound`、`Classical.choice`

该检查会对不在允许列表中的依赖主动报错；本次步骤以成功状态结束。

### 4. 八个最终主定理审计

`AuditMain.lean` 对以下八个最终声明逐一执行 `#print axioms`，八项均成功，且输出仅涉及上述 Lean 标准公理：

1. `AVCheck.ActualMainKernelCertificate.actualPeriodExistence`
2. `AVCheck.ActualMainKernelCertificate.polynomial_uniqueness`
3. `AVCheck.ActualMainKernelCertificate.actual_high_symbol_identification`
4. `AVCheck.ActualMainKernelCertificate.nonadmissible_associated_variety`
5. `AVCheck.ActualMainKernelCertificate.main_all_levels`
6. `AVCheck.ActualMainKernelCertificate.nonadmissible_nilpotent_intersection`
7. `AVCheck.ActualMainKernelCertificate.all_rational_ds_nonzero`
8. `AVCheck.ActualMainKernelCertificate.all_rational_principal_ds_nonzero`

`CheckMain.lean` 成功输出了以上八个声明的完整类型签名。

## 审计日志与可复核材料

本次运行将四个命令的输出上传为 GitHub Actions artifact：

- 名称：`lean-r9-audit-logs`
- Artifact ID：`17828152250`
- 文件大小：45,847 bytes
- SHA-256：`eef7354848119b815173a1693aabee3adf83205a858851817ae0867ae3dc11c9`
- [Artifact 下载页面](https://github.com/jshemail12345-debug/TypeA_AV_Lean_R9/actions/runs/51728545017/artifacts/17828152250)

Artifact 按 workflow 设置保留 14 天；本报告和仓库已有的 R9 源码、覆盖说明及历史报告则保留在 Git 仓库中。若需在 artifact 过期后复核，可在仓库根目录按 `README.md` 和 `reports/VERIFY_R9_CN.md` 的指令重新运行。

## 数学范围与解释边界

本次成功结果严格说明：**受检仓库快照能在指定 Lean/Mathlib 环境中完整构建；配置的声明级与环境级公理审计成功；八个最终定理声明的内核公理依赖检查成功。**

这不等价于将论文引用的所有数学来源从头到尾在 Lean 中重建。工程仍通过显式结构字段、定理输入或来源接口使用若干外部结果，包括：

- Jin 的极大理想奇异向量生成定理；实际 VOA 状态空间、负电流作用、PBW/`C_2` 投影与符号空间识别；
- 小符号表示论识别，以及 ES 分类、BGS 理想交公式；
- AJM 非零性、ADS 径向方程的适用性、Morris 圆积分公式与高符号来源；
- Jordan 标准形、Gerstenhaber 幂零轨道闭包支配定理；
- 已知水平的 VOA 结果（包括 GK、FF/FG、Arakawa 等）及 DS associated-variety/非消失输入；
- 标准代数几何中的不可约像、闭包与纤维维数等结果。

这些接口的具体字段、前提和论文对应位置以 [`R9_SOURCE_MAP_CN.md`](R9_SOURCE_MAP_CN.md) 为准。主证明链与 Appendix 内部推导的 Lean 核验成功，不应表述为所有引用定理、VOA 底层结构和完整代数几何理论均已无前提地形式化。

另需区分：本 workflow 的公理审计是依赖图审计，不是对源码中字符 `sorry` 的独立文本搜索。不能把本报告扩展解释为对所有外部数学来源或源码文本的无限范围保证。

## 受检快照与本报告的关系

本次 CI 验证的是提交 `dea977ba9803355a4e21f482f9be01cb6b6fe2c3`。本报告在该验证结束后作为文档追加到仓库；报告提交不修改 Lean 源文件、`lakefile.toml`、工具链或工作流。后续任何 Lean 源码或依赖配置变更，都应以新的 GitHub Actions 运行结果作为新的验证依据。
