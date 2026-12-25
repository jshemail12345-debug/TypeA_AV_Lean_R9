# R9 最终主证明链内核核验

## 核心结论

R9 已将此前剩余的 Appendix 实际解析证明全部接入主证明链：

1. 用有序纤维双射实现真正的积分变量置换，并证明实际积分域、限制测度与换元等式。反转的配对方向给出实际 πi 对数修正；由规范积分端点的解析比较得到一致相位。
2. 对实际终端列，将 ε 极限、归一化、top 收缩核归属、整体逆旋转、穿孔行置换及规范目标列重排序精确串联。各目标列的实际相位已纳入同一交换系数族，单变量的关键绕行相位比保留。
3. 对每个相邻生成元，从实际规范半径构造固定分段路径、其实际周期基、完整输运与所有有效源列的交换等式；不再假设解析周期系统、交换系数、绕行关系或最终目标列等式。
4. 从实际构造得 `ActualMainKernelCertificate.actualPeriodExistence`，进而得到 `polynomial_uniqueness`（有限生成，复维数不超过 1）与高符号的非零比例识别。这两个结论不再输入独立 monodromy/period system。
5. `ActualMainKernelCertificate.main_all_levels` 将 Jordan 矩阵的消失判别、实际分解类退化闭包与五种水平分支接入主定理；新增全正有理水平的 DS 非消失、principal DS 阈值以及 SYZ 比较中的最大分拆/逐块参数算术。

实际使用的初始长度在严格正几何边界内选取；若某些外部射线原先更短，初始统一长度阶段可延长而非缩短它们。该验证采用有效的具体正长度路径，所有正则性、拼接、输运均已证明，并未修改原稿。

## 核验入口

- `AVCheck/CertificateR9.lean`：累积聚合入口。
- `AVCheck/ActualMainKernelCertificate.lean`：最终主证明链，公开定理：
  - `actualPeriodExistence`（无独立 period 系统前提）；
  - `polynomial_uniqueness`；
  - `actual_high_symbol_identification`；
  - `nonadmissible_associated_variety`；
  - `main_all_levels`；
  - `nonadmissible_nilpotent_intersection`；
  - `all_rational_ds_nonzero`；
  - `all_rational_principal_ds_nonzero`。

## 证书的准确边界

本工程已闭合上述实际 Appendix/高符号/主公式的内部证明装配，不再保留之前独立的周期、轮廓、交换相位或几何退化 readout 前提。

仍然保留论文明确引用的结果及 VOA/表示论来源接口。例如 Jin 生成元定理、AJM 非零性、ADS 的实际径向方程、ES/BGS 的理想识别、Morris 积分公式、PBW 与符号空间对应、Jordan/Gerstenhaber、FF/FG、GK、Arakawa 等。对具体 VOA 的符号空间识别以明确的结构字段表达，未从零重建 VOA 和 Cherednik 表示论。代数簇不可约性与纤维维数/全簇 Krull dimension 使用标准代数几何定理的部分，未从零构建其完整库；已核验实际中心化子维数、参数空间维数及幂零交集。详见 `R9_SOURCE_MAP_CN.md`。

因此准确表述为：

> 主证明链及 Appendix 的关键数学推导已完成 Lean kernel check（显式来源接口下），0 sorry，0 自定义公理。

不可表述为“整篇论文所有引文、所有 VOA 底层定义与定理均已完全无前提地从 Lean 标准公理重证”。

原稿 `TypeA AV(2).tex` 未修改，SHA-256：
`adc7cd119818118771596801e257dcf369b6ceac3442ec2c78bc0a437a1ac11f`。

## 最终核验统计

- **148 个项目 Lean 源码模块**（包括聚合证书），**71,352 行**。
- **5,318 个显式命名声明**逐项审计通过（R9 新增 242 个）；所有 R9 新增声明同时在最终聚合环境下再次审计。
- **9,308 个安全项目常量**全环境依赖审计通过。
- **0 sorry、0 自定义公理**；依赖仅有 Lean 的 `propext`、`Classical.choice`、`Quot.sound`。
- `CertificateR9`、`AVCheck` 根入口以及最后八个主声明全部通过。R8 的全环境扫描在本轮另行复跑，也已通过。

原稿及 R8 旧 Lean 模块源码未改。具体审核信息见 `kernel-check.log`、`environment-audit.log`、`main-kernel-check.log` 及 `main-theorem-signatures.log`。
