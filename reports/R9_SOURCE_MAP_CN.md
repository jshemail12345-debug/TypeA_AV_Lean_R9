# 原稿与 Lean 源接口对照

本工程的目标是核验原稿的关键证明链，不从零重建整个 VOA、Cherednik 代数、W 代数或代数几何库。所有接口均以 Lean 定义、结构或定理前提出现，不作为自定义公理声明。

## 原稿主要结论与内部核验

| 原稿部分 | 对应内部证明模块 |
|---|---|
| 负电流生成理想的 (C_2) 零点读取 | ActualFinalAssembly.projectedGenerated_seed |
| 小符号矩阵消失条件（必要与充分） | ActualSmallSymbol, ActualCovariantReadout, ActualFinalAssembly.actual_matrixSymbolTests |
| 圆周积分径向方程与 top 投影、实际高符号 | ActualHighCircleBridge, ActualTopSymbol, ActualHighIdentification.highSymbol_identify |
| Appendix 规范周期基非奇异 | ActualPeriodBasisComplete, ActualCanonicalExchangeInitial |
| Appendix 五段轮廓传递、固定穿孔变形、交换系数及绕行 | ActualStraightGrowthChain, ActualGrowthOccTransport, ActualExchangeCellLimits, ActualTerminalPairColumn, ActualPairTargetReference |
| 实际高周期系统的组装 | ActualGeneratorPhaseChoice, ActualCanonicalGeneratorGeometry, ActualColumnReferenceAssembly, ActualGeneratorColumnComplete.actualHighPeriodSystem, ActualMainKernelCertificate.actualPeriodExistence |
| Appendix 多项式解维数不超过 1 | ActualMainKernelCertificate.polynomial_uniqueness |
| 幂零 Jordan 条件组合、实际矩阵退化与分解类闭包 | ActualFinalAssembly.actual_seed_common_locus, ActualSeparatedClass, ActualGroupedGeometry |
| 全水平结合簇主定理装配 | ActualMainKernelCertificate.main_all_levels |
| 非 admissible 最大幂零交集及中央化子维数 | ActualMainKernelCertificate.nonadmissible_nilpotent_intersection, ActualSeparatedClass.maximalNilpotent_center_finrank |
| 所有正有理水平的 DS 非消失及 principal DS 判据 | ActualMainKernelCertificate.all_rational_ds_nonzero, all_rational_principal_ds_nonzero |
| SYZ 比较中的最大分拆及覆盖对偶块参数 | ActualSYZPartition.cappedRows_is_selected, coveringBlockRows_shape |

## 保留的明确输入

- Jin 原稿所引用的极大理想奇异向量生成定理；实际 VOA 的状态空间、负电流作用、PBW/(C_2) 投影与相关符号空间的识别（`NonAdmissibleSymbolInput.jin`、`pbw`、`associatedVariety`）。
- 小符号的实际表示论识别及张量协变公式、ES 分类和 BGS 理想交公式（`SmallSymbolSource`：`equivariant`、`es`、`bgs`、`symbolSpan`）。在这些精确输入之上，小符号的 Jordan 秩条件不再作为假设。
- AJM 非零定理、ADS 径向方程在实际高生成元上的适用性及高符号跨度识别（`HighSymbolSource`、`HighGeneratorSymbolInput`）；Morris 圆积分的外部公式 `MorrisHigh`。非零性、top 投影、圆积分径向方程、交换周期唯一性和高符号零点检测的内部证明单独核验。
- 普通复矩阵 Jordan 标准形与 Gerstenhaber 幂零轨道闭包支配定理（`JordanNormalFormSource`、`NilpotentJordanSource`、`NilpotentDominanceSource`）。
- 原稿已引用的已知水平的 VOA 结果（GK、FF/FG、Arakawa 等，`KnownActualLevelSource`）；外部 Arakawa DS associated-variety/非消失定理在实际轨道上的应用，作为 `DSnonzero ↔ A∈AV` 输入。
- SYZ 的 cyclotomic level、Bala--Carter Levi 和 covering-duality 定义/引用公式本身不从零构建；选择最大分拆和对应大小、逐块分拆的算术确已核验。
- 几何推论中使用的标准代数簇不可约像、闭包与纤维维数定理没有重建完整 Zariski 拓扑/Krull dimension 库。工程核验了实际 trace-zero 参数空间维数、Jordan 中央化子维数与幂零交集的代数/算术；不可约及全簇维数由这些标准外部几何定理推出，不能声称整个代数几何库已经形式化。

这些是定理的明示参数/接口，不能把“无 sorry、无自定义公理”理解成所有引文和 VOA 底层结构也已经从 Lean 标准公理独立重证。原稿保持未修改。
