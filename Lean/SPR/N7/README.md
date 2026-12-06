# 七阶独立区间族 SPR

公开定理 `SPR.N7.robustSPR` 位于 [Lean/Main.lean](../../Main.lean) 并证明 `SPR.N7.RobustSPRStatement`，即 `SPR.General.P 7`。它量化任意七个独立闭区间，允许退化，要求全箱严格 Hurwitz，并给出同一个实际恰七次的实分子，覆盖原箱所有成员和全部有限实频。

书面证明入口见[首一七阶定理和原箱返程](../../../N7/research/notes/general/n7_constant_endpoints_20261205T060622Z/theorem.md)。

| 模块 | Lean 内容 |
| --- | --- |
| [CompactRows](../General/CompactRows.lean)、[RowDuality](../General/RowDuality.lean) | 原配对的紧化延拓与零、无穷端。稳定箱综合等价于紧行凸包不含原点 |
| [FirstLoss](../General/FirstLoss.lean)、[BoxFirstLoss](../General/BoxFirstLoss.lean)、[ContactRows](../General/ContactRows.lean) | 沿原箱中点缩放取首次失效。单位弱向量和正权接触来自同一只箱，支撑维数在弱向量的核内计算 |
| [FirstLoss](FirstLoss.lean)、[Widths](Widths.lean) | 最小宽度代表、两轴真宽和七阶奇宽除以平方频率坐标平方后的单调性 |
| [FixedAxis](FixedAxis.lean) | 任一整条奇偶轴固定时的完整七阶综合 |
| [PairingContacts](../General/PairingContacts.lean) | 实际源的平方频率谱非零，每个正接触至少二重，七阶每张实际谱至多三个不同正接触 |
| [WeakReference](WeakReference.lean) | 原箱的同一弱分子实际次数为六或七，首项严格正，全有限频配对非负，至多有一个原点根，其余根严格在左半平面 |
| [ContactAxes](../General/ContactAxes.lean)、[ContactSupport](ContactSupport.lean) | 正频接触的两个分子轴值均非零。实际分母是唯一最小配对顶点。两轴由同一非零有符号高度表示，首失证书可按互异频率排序 |
| [ContactDeterminant](ContactDeterminant.lean)、[ScalarContactMoments](ScalarContactMoments.lean) | 全八维分子空间的奇偶行列式满射到次数至多六的多项式。原正权零矩给出八个互异标量求值，包括物理端点 |
| [CanonicalContact](CanonicalContact.lean)、[PhysicalContactMoments](PhysicalContactMoments.lean) | 从原接触中排序和选取同一箱的规范证书。可用的物理端恰由参考的首、常系数决定。恢复未紧化的配对，不增添对分子的限制 |
| [ProperZeroContact](ProperZeroContact.lean)、[ProperZeroCellCounts](ProperZeroCellCounts.lean) | 常数项为零的六次参考给出同一原箱上的六个正点、交替高度及带双端正权的八列消去。五个根间单元取得四个符号容量上界后的计数矛盾 |
| [AffineResidualQuadrature](AffineResidualQuadrature.lean)、[ResidueMonotonicity](../General/ResidueMonotonicity.lean) | 仿射余项的平方根乘积五点求积符号，包含常数余项。负留数与首一多项式的长除给出同一极点间隔内严格单调 |
| [ProperZeroLowerCount](ProperZeroLowerCount.lean)、[ProperZeroUpperCount](ProperZeroUpperCount.lean)、[ProperZeroRemainingCells](ProperZeroRemainingCells.lean) | 两条真实偶端各至多三个接触。六条接触只剩 `[0,1,1,2,2,3]` 或 `[0,1,2,3,3,4]` |
| [ProperZeroReciprocal](ProperZeroReciprocal.lean)、[SaturatedPencilLayout](SaturatedPencilLayout.lean)、[ProperZeroExclusion](ProperZeroExclusion.lean) | 直接反转同一真实奇端的两张角谱，在倒数频率上用两种五点布局排除余下两字，从而排除双端 |
| [RemainingContactMoments](RemainingContactMoments.lean)、[RemainingContactGeometry](RemainingContactGeometry.lean) | 原极小首失箱有七条或八条有序正频行，至多一个物理端。各行来自实际普通顶点，同一份正权消去全部原列 |
| [CornerComparisons](CornerComparisons.lean)、[ComparisonAxes](ComparisonAxes.lean)、[ComparisonSignVariation](ComparisonSignVariation.lean) | 原顶点比较式的接触符号、去原点因子、单端次数界及严格符号变化的根计数 |
| [ComparisonOrigin](ComparisonOrigin.lean)、[ComparisonTail](ComparisonTail.lean) | P01 和对称 P02 比较式的两端符号与次数。涵盖零端对称比较式为零及无穷端最高项降次 |
| [PhysicalRootBands](PhysicalRootBands.lean) | 真实成员的独立奇偶混合、全箱奇偶根带及十八个端点和中点根事件的严格顺序 |
| [ContactPhase](ContactPhase.lean)、[PhaseCells](PhaseCells.lean) | 连续相位差始终在闭直角内。正频接触取其中一端，方向由原接触高度决定 |
| [ReferenceRootEvents](ReferenceRootEvents.lean)、[SourcePhaseBands](SourcePhaseBands.lean)、[SourceEventPositions](SourceEventPositions.lean) | 真实参考根与源根的顺序、每条接触两侧的真实根计数，以及源相位单元和角容量 |
| [CandidatePhaseWords](CandidatePhaseWords.lean)、[ContactWordRealization](ContactWordRealization.lean) | 任一真实证书的接触字属于初筛名单。八正按首高正、负分别有 39、4 个字，两类单端各有 8 个字 |
| [InteriorWordGeometry](InteriorWordGeometry.lean) | 从真实字的一行恢复参考、源的开相位单元和实际箱角，保留单端行偏移及原点相位移。两种单端的 Hurwitz 参考核均恰六次 |
| [TraceEvents](TraceEvents.lean) | 平方频率上的至多 32 个实际位置及五种事件组合。核验同点的根奇偶性、角选择和另一轴的严格配对 |
| [SourceEventSigns](SourceEventSigns.lean)、[ReferenceEventSigns](ReferenceEventSigns.lean) | 真实源轴跨根翻号。根处准确读零，参考的开单元和边界符号与递推表一致 |
| [ComparisonReadout](ComparisonReadout.lean)、[ContactReadout](ContactReadout.lean) | 七个比较式在普通采样及实际接触上的严格读数，包含由中点号推得的异角读数 |
| [TracePositions](TracePositions.lean)、[TraceReadouts](TraceReadouts.lean)、[TraceRootGuards](TraceRootGuards.lean)、[TraceContactPositions](TraceContactPositions.lean) | 实际计数、空隙的七路读数、根事件的异奇偶轴端号，以及接触字索引和正频行的高度 |
| [ComparisonChangeCounts](ComparisonChangeCounts.lean)、[PhaseWordSieve](PhaseWordSieve.lean) | 严格变号逐个给出不同正根。原点真根另占一次数，补读一个端号至多增加一次计数。有限递推接受符合预算的路径，缓存保持结果 |
| [DiagonalBudgets](DiagonalBudgets.lean) | 两个对角比较式均非零且次数至多六。六次系数等于六次原系数宽度的相反数 |
| [TraceRootTransitions](TraceRootTransitions.lean)、[TraceContactTransitions](TraceContactTransitions.lean) | 三种单事件和两种同时事件都给出真实的有限转移，七路读数与实际值相容 |
| [PhysicalWalk](PhysicalWalk.lean)、[SampledWalk](SampledWalk.lean)、[EndpointBudgets](EndpointBudgets.lean) | 排序、逐隙取样及真实变号计数。零端读数为零或尾端降次时，各用一个次数额度补记端号 |
| [SurvivingPhaseWord](SurvivingPhaseWord.lean) | 原命题失败必给出宽度分数极小的稳定失败箱上的真实接触字，且该字通过完整有限搜索 |
| [PhaseWordCatalogue](PhaseWordCatalogue.lean) | 对 59 个初筛字核验整个有限搜索，得到首高正内部、首高负内部、零端和无穷端各有 6、4、5、5 个保留字 |
| [PhysicalLayouts](PhysicalLayouts.lean) | 将余字表与全部已证实际角谱矛盾接合，证明假想的极小首失箱只能给出表中的八种真实单端布局 |
| [DirectFiveSpectra](DirectFiveSpectra.lean) | 从内部 `02234556` 提取共用上偶端的五条原行、参考极点和接触次序、上角谱的三个平方因子与正常数余因子、下角谱的两个平方因子与弱非负三次余因子，并保留同一普通奇宽的谱差 |
| [DirectFivePolePrices](DirectFivePolePrices.lean)、[DirectFivePoleChart](DirectFivePoleChart.lean)、[DirectFiveCostBounds](DirectFiveCostBounds.lean) | C06 从原极点和原偶端逐个消去中、末偶根。保留原头根，在该根处取得完整的严格头价，并由两处下谱接触取得严格弦价 |
| [DirectFiveTransportInput](DirectFiveTransportInput.lean)、[DirectHermite](DirectHermite.lean)、[DirectFiveTransportAlgebra](DirectFiveTransportAlgebra.lean) | 原头根处的下谱余因子严格正，原参考奇轴由两处下谱接触的值与斜率唯一确定。验证两个变参方向的 Hermite 恒等式、增益导数和固定头测试的完整价格恒等式 |
| [DirectFiveVariation](DirectFiveVariation.lean)、[DirectFiveCollision](DirectFiveCollision.lean) | 两个 Hermite 偏导沿任意可微参数路径合成。普通宽的基函数在第一下接触处斜率严格正，因此移动末根与第二下接触碰撞时增益严格负 |
| [DirectFiveHeadFlow](DirectFiveHeadFlow.lean)、[DirectFiveHeadLevel](DirectFiveHeadLevel.lean)、[DirectFiveRootWindow](DirectFiveRootWindow.lean) | 固定物理头测试的显式等值分支及其导数。比值的变化含精确因子 `t - f`，三处根窗由端点符号恢复，容许末根窗的右端点取等 |
| [DirectFiveMonotone](DirectFiveMonotone.lean)、[DirectFiveLastWindow](DirectFiveLastWindow.lean) | 正则区间向左移动时移位参数和增益都严格减小，头根以上且末根以下的固定频率比值非增。若路径右侧的末根偏增益为正，正则极限处偏增益为零会与严格负的二次曲率冲突 |
| [DirectFiveInitial](DirectFiveInitial.lean)、[DirectFiveSpectralFlow](DirectFiveSpectralFlow.lean) | 原五行给出同一普通宽和正则初始点。原头测试严格为正，初始下谱等于原箱的实际下角谱。沿正则区间保持头根以上的下谱非负，末根之后由三颗参考根的符号控制 |
| [DirectFiveRegularSet](DirectFiveRegularSet.lean)、[DirectFiveInterval](DirectFiveInterval.lean) | 紧头频带的统一严格正性是开条件。最大左向正则区间有有限左端，单调有下界的移位参数在该端有右极限 |
| [DirectFiveTerminal](DirectFiveTerminal.lean)、[DirectFiveTransportPrices](DirectFiveTransportPrices.lean)、[DirectFiveTransport](DirectFiveTransport.lean) | 从原五行出发达到零移位或头根以下新增下接触，保留全部严格参考根窗及下谱在闭正半轴的非负性。两条完整费用均有原端与零增益端的正裕量下界 |
| [DirectFiveTerminalSpectra](DirectFiveTerminalSpectra.lean) | 终点上下谱是实际多项式，直接二次以下奇宽给出首一七次及两处下接触。零移位时二者可除去物理因子 `X`，降阶下谱在整个闭正半轴非负 |
| [DirectFiveTerminalResiduals](DirectFiveTerminalResiduals.lean) | 正移位的下谱准确分解成三处双接触与一个严格负根。零移位的降阶下谱除去两处双接触后为首一二次弱非负多项式，允许常数项为零 |
| [DirectFiveOriginPrice](DirectFiveOriginPrice.lean)、[DirectFiveOriginBridge](DirectFiveOriginBridge.lean) | 零移位时同一三颗参考极点将正的物理头频处的严格费用推至物理原点，保留原二次余谱及真实奇宽 |
| [DirectFiveCubicComparison](DirectFiveCubicComparison.lean)、[DirectFiveSqrtCurvature](DirectFiveSqrtCurvature.lean) | 正移位排除所需的四点三阶导数比较与平方根三次部分的代数下界。四点比较以三次 Rolle 取得，平方后的差为非负系数多项式 |
| [DirectFiveSqrtJets](DirectFiveSqrtJets.lean)、[DirectFiveSqrtProduct](DirectFiveSqrtProduct.lean)、[DirectFiveSqrtInterpolation](DirectFiveSqrtInterpolation.lean) | 平移至正半轴后，核验平方根加权三次式的三阶导数不超过 `-6`，包括外常数相等及平移后某根为零。四点比较由该导数界给出 |
| [DirectFivePositiveShift](DirectFivePositiveShift.lean)、[DirectFiveQuadraticCases](DirectFiveQuadraticCases.lean) | C12 正移位终点的完整矛盾。原五行只剩零移位终点。闭正半轴弱非负的首一二次余谱分成处处严格正、正双根和两根非正三型 |
| [DirectFiveReducedChart](DirectFiveReducedChart.lean)、[DirectFiveNonpositiveRoots](DirectFiveNonpositiveRoots.lean)、[DirectFivePositiveDoubleRoot](DirectFivePositiveDoubleRoot.lean) | 保留同一降阶上下谱、参考极点、缩放普通奇宽及两条完全费用。C13 以原点头价排除两颗非正实根，C13–C14 以弦价或普通奇宽的一次系数排除正双根 |
| [DirectFiveDefiniteTerminal](DirectFiveDefiniteTerminal.lean) | 原五行只余零移位、正定二次余谱的端面，保留全部真实根窗和两条严格费用 |
| [DirectFiveDefiniteBudget](DirectFiveDefiniteBudget.lean)、[DirectFiveAffineNormalization](DirectFiveAffineNormalization.lean)、[DirectFiveDefiniteChart](DirectFiveDefiniteChart.lean) | 正定余谱中心严格正。仿射归一后保留同一奇宽的符号、物理原点和后两极点的实际头价 |
| [DirectFiveContactPolynomial](DirectFiveContactPolynomial.lean)、[DirectFiveReciprocalWidth](DirectFiveReciprocalWidth.lean)、[DirectFiveContactSigns](DirectFiveContactSigns.lean) | 从三颗真实参考极点得到精确二次余因子。两张谱的乘积确定同一归一宽度的全部系数 |
| [DirectFiveRealQuadraticBounds](DirectFiveRealQuadraticBounds.lean)、[DirectFiveTurnRatios](DirectFiveTurnRatios.lean)、[DirectFiveWidthGate](DirectFiveWidthGate.lean) | 利用原点导数门和两处实际接触排除大因子分支，并在余分支取得早接触的正归一坐标 |
| [DirectFiveDefiniteExclusion](DirectFiveDefiniteExclusion.lean)、[DirectFiveWordExclusion](DirectFiveWordExclusion.lean) | 反射谱恢复同一参考的实际头价，严格递减与原五行的费用顺序矛盾，排除最后一个内部字 `02234556` |
| [SieveSearchCertificate](SieveSearchCertificate.lean) | 精确终止条件和后继表的核验证书。相同位置和前序符号下，较大变号计数可复用较小计数的排除证书。[PhaseWordCatalogue](PhaseWordCatalogue.lean) 使用这一接口验证完整余字表 |
| [PhysicalContactCorners](PhysicalContactCorners.lean) | 从实际接触字的一项恢复同一箱在该行选用的偶端和奇端 |
| [NormalizedInteriorContacts](NormalizedInteriorContacts.lean)、[InteriorCornerSpectra](InteriorCornerSpectra.lean) | 八正证书的参考核仍恰七次。归一角谱首一、零点值严格正，保留全频弱性与实际接触零；偶参考零处同奇端的两谱等值，上奇谱与下奇谱的差恰为原奇宽乘参考奇轴及平方频率 |
| [PhysicalReversal](PhysicalReversal.lean) | 原点端的七个真实源在反转下保持严格 Hurwitz。变换频率和正权后，全部八列的矩关系从常数端移到首项端 |
| [ReversedOddWidth](ReversedOddWidth.lean) | 零端反转后三次奇宽的两点对数导数界。两点切向余量和晚权不超过早权四倍时，加权总费用严格为正。晚点严格交叉不等式给出比值下界 |
| [EightTailSaturation](EightTailSaturation.lean) | 首一七次谱三处正接触留下严格负的一次余根。两处正接触留下首一三次余因子，在整个闭正半轴非负，包括原接触点 |
| [EightTailResidualRoots](EightTailResidualRoots.lean) | 三次余因子的负实根和剩余二次分型。剩余二次可写为复模平方，或由两颗严格负的不同实根给出 |
| [RootChart](RootChart.lean)、[EightTailModulus](EightTailModulus.lean)、[EightTailExclusion](EightTailExclusion.lean) | 五个下接触和指定根序给出余因子的模预算，排除全实分支。复模分支的反射中频与尾频的严格价差和普通奇宽单调性矛盾 |
| [TwoContactWidthBudget](TwoContactWidthBudget.lean)、[OddWidthHermite](OddWidthHermite.lean)、[EarlyContactWidth](EarlyContactWidth.lean) | 两个实际下接触的两点三数据迫使奇宽二次系数严格超过早点比值。晚点比值至少达到该二次系数，涵盖奇宽降次 |
| [PoleExchange](PoleExchange.lean)、[PoleInterpolation](PoleInterpolation.lean)、[TwoExchangePrice](TwoExchangePrice.lean) | 两次同隙换根保留留数严格正。部分分式精确给出反向比值不等式 |
| [TwoExchangeSpectra](TwoExchangeSpectra.lean)、[TwoExchangeWordExclusion](TwoExchangeWordExclusion.lean) | 两条原角谱的五个接触与原奇宽给出矛盾，排除首高为正的真实八正字 `01122346` 和 `01122446` |
| [CubicWidthHermite](CubicWidthHermite.lean)、[ReciprocalCornerSpectra](ReciprocalCornerSpectra.lean)、[ReciprocalTwoExchangeWord](ReciprocalTwoExchangeWord.lean) | 宽度比较涵盖含三次项的完整反序奇宽。原角谱和接触按同一七次反转，保留实际变首项，排除首高为正的 `02244556` 和 `02344556` |
| [ProjectiveCubicHermite](ProjectiveCubicHermite.lean)、[ProjectiveCubicWidth](ProjectiveCubicWidth.lean) | 真三次宽的射影齐次化保留负轴极点和正留数。该留数受原宽上界约束，两处上角双切与末下角接触排除首高为负的 `12334455` |
| [ProjectiveHermite](ProjectiveHermite.lean)、[ProjectiveOddWidth](ProjectiveOddWidth.lean)、[ProjectiveContactChart](ProjectiveContactChart.lean) | 射影坐标中逐个消去递增因子，核验二次基函数的三阶差商，从真实的两处上角接触推出原奇宽的严格比值关系 |
| [ProjectiveWordExclusion](ProjectiveWordExclusion.lean) | 两张原角谱在中间参考奇极点同时严格正。末点是下角的第三个接触，迫使射影宽度关系与两次换根不等式矛盾，排除首高为负的真实八正字 `11223345` |
| [BalancedResidual](BalancedResidual.lean)、[BalancedTailContacts](BalancedTailContacts.lean)、[BalancedCornerExclusion](BalancedCornerExclusion.lean) | 同一余三次的早接触曲率迫使它严格递增，两处晚接触迫使它在第二奇根与第二参考奇根间严格下降。比较涵盖三次普通奇宽及可变正首项 |
| [BalancedRootCharts](BalancedRootCharts.lean)、[BalancedWordExclusion](BalancedWordExclusion.lean)、[ReciprocalBalancedWord](ReciprocalBalancedWord.lean) | 直接、倒频两图共用平衡矛盾。从原箱八条真实行恢复根序、两处下偶正值及实际角谱，排除首高为负的 `11223344` 与 `22334455` |
| [NegativeInteriorProfile](NegativeInteriorProfile.lean) | 内部首高为负的初筛恰有四字，逐字排除后整支关闭 |
| [DirectHeadPrice](DirectHeadPrice.lean) | 直接端面图的后两极点，共同正因子约去后，严格递减的乘积迫使第三极点费用小于第二极点费用 |
| [TwoPoleEndpointPrice](TwoPoleEndpointPrice.lean) | 单端两次换根保留无穷常数。六次谱允许降次，原上奇首幅仍给正的空隙费用及普通宽早接触的严格 Hermite 上界 |
| [TwoPoleResidual](TwoPoleResidual.lean)、[TwoPoleCornerExclusion](TwoPoleCornerExclusion.lean) | 单端 E05 的角谱矛盾。早接触迫使二次以下余谱在首接触之后非减，晚接触迫使同一余谱在两固定点严格下降 |
| [TwoPoleRootCharts](TwoPoleRootCharts.lean)、[EndpointReferenceSpectra](EndpointReferenceSpectra.lean)、[InfinityBalancedWord](InfinityBalancedWord.lean) | 把无穷端 `1122334` 的七条原实际接触接到 E05。最后参考偶根处的严格符号给出下奇轴中根的上界，六次谱允许降次 |
| [ReciprocalEndpointReference](ReciprocalEndpointReference.lean)、[OriginReciprocalSpectra](OriginReciprocalSpectra.lean)、[OriginBalancedWord](OriginBalancedWord.lean) | 保留原零端 `2334455` 的七条有限行。反转六次参考核和原七次源角谱，把实际根序、接触零点及反序三次奇宽接到同一 E05 矛盾 |
| [InfinityGrowthRows](InfinityGrowthRows.lean)、[InfinityGrowthSpectra](InfinityGrowthSpectra.lean) | 三个原无穷端词共用五条真实行。恢复上下奇角谱、偶源根窗、严格参考根号和同一普通奇宽 |
| [EndQuadraticChord](EndQuadraticChord.lean)、[EndFourHeightShape](EndFourHeightShape.lean)、[InfinityGrowthFirstPrice](InfinityGrowthFirstPrice.lean) | A24 的严格首价由同一原源的两点割线给出。两张二次余谱的弦价迫下余谱首项正、一次项负且全实非负 |
| [InfinityGrowthTailPrice](InfinityGrowthTailPrice.lean)、[OriginGrowthRows](OriginGrowthRows.lean) | 同一普通偶宽给实际无穷档尾价。三个对应原零端词保留原角标及倒频接触，得到反序后的同五行布局 |
| [OriginGrowthSpectra](OriginGrowthSpectra.lean)、[OriginGrowthPrices](OriginGrowthPrices.lean) | A25 的反转谱和完整反序三次奇宽。核验同一反转箱的首价、尾价和两张余谱的实际首项差 |
| [EndProjectiveSpectra](EndProjectiveSpectra.lean)、[EndProjectiveNormalization](EndProjectiveNormalization.lean) | A26 的单极点谱恒等式、同一价格读数的正比例与普通宽的首项和系数条件 |
| [SinglePolePriceNumerator](SinglePolePriceNumerator.lean)、[SinglePolePriceNegative](SinglePolePriceNegative.lean) | J01 的二次价格式、严格首价给出的共同负读数，以及该二次式的两个真正早根 |
| [SinglePoleBaseline](SinglePoleBaseline.lean)、[RetainedFourHeightPrice](RetainedFourHeightPrice.lean) | 实际谱与普通宽的共同归一化，及保留原首末源根的严格三项费用 |
| [SinglePoleJointPrice](SinglePoleJointPrice.lean)、[SinglePoleWidthMoments](SinglePoleWidthMoments.lean)、[SinglePoleHalfDistance](SinglePoleHalfDistance.lean) | 同一对源根给出的两条仿射价格下界，以及通过谱恒等式最高系数和在 1 处的一阶导数求得的精确宽度矩 |
| [SinglePoleHalfDistanceSynthesis](SinglePoleHalfDistanceSynthesis.lean)、[PhysicalSinglePole](PhysicalSinglePole.lean) | A27 与 A33 的严格半距门槛。三个零端与三个无穷端布局均使用原箱同一源根和真实宽，推出归一化首极点严格小于 (1/2) |
| [PhysicalSinglePoleReduction](PhysicalSinglePoleReduction.lean)、[SinglePoleMotionChart](SinglePoleMotionChart.lean)、[SinglePoleExitClassification](SinglePoleExitClassification.lean) | 六个布局的仿射变形保留同一普通宽和同一严格负读数，终点为正定中点或第一极点前的实双根。其余两个单端词保留原箱的宽最小证书 |
| [SinglePoleMidpointWidthChord](SinglePoleMidpointWidthChord.lean)、[SinglePoleWidthMass](SinglePoleWidthMass.lean)、[SinglePolePriceTransport](SinglePolePriceTransport.lean) | 中点的四个普通宽读数满足同一条两端弦；两端质量保留总量和迟矩，同一早测试点的价格可用首末残差读数比较 |
| [SinglePoleMidpointSynthesis](SinglePoleMidpointSynthesis.lean)、[SinglePolePureOrSquare](SinglePolePureOrSquare.lean) | 在固定早晚接触读数和正三次宽质量下取紧极小值。正定的中点进一步到达纯三次普通宽，除非先到达首参考极点前的实双根 |
| [SinglePoleSquareSynthesis](SinglePoleSquareSynthesis.lean)、[SinglePoleWidthFaceReduction](SinglePoleWidthFaceReduction.lean) | 实双根沿同一三个参考点移动。保住严格首价及正三次普通宽，直到普通常数宽或二次宽之一为零 |
| [SquarePriceActualWindow](SquarePriceActualWindow.lean)、[SquarePriceWidthReadout](SquarePriceWidthReadout.lean) | 将末参考极点缩放为 1，保留精确开价格窗，并从同一谱恒等式读取普通宽的四个系数 |
| [MidpointConclusion](MidpointConclusion.lean)、[MidpointDyadicResult](EndpointCertificate/MidpointDyadicResult.lean) | 十八个以精确整数控制系数核验的闭子域排除纯三次正定中点，六个共用布局进入实双根宽度端面 |
| [SquarePriceFaceChart](SquarePriceFaceChart.lean)、[ZeroWidthFacePriceBridge](ZeroWidthFacePriceBridge.lean) | 从同一归一化实双根谱及零常数普通宽推出同一组三个严格价格的符号约束 |
| [DirectLastEvenFace](DirectLastEvenFace.lean)、[DirectLastOddFace](DirectLastOddFace.lean)、[PhysicalWidthReduction](PhysicalWidthReduction.lean) | 保持实际分母角谱的严格交错并重放七行。原箱宽度极小性推出直接末词的一次奇宽为零、常数偶宽或二次偶宽为零 |

双端与全部真实内部布局已经排除。[PhysicalLayouts](PhysicalLayouts.lean) 将假想失败归约到同一极小首失箱的八种单端布局。零端余 `1223344`、`1223345`、`1223355`、`1223455`，无穷端余 `1123445`、`1133445`、`1233445`、`2233445`。[PhysicalWidthReduction](PhysicalWidthReduction.lean) 将六个共用单极点图的布局归约到零常数宽或零二次宽的实双根，并保留其他两个末词的原箱证书。两个共享实双根端面已由下面的整域证书排除。原零端词 `1223455` 和原无穷端词 `1123445` 的全部分支由下表组装。


| 端点组装 | 已形式化的接口 |
| --- | --- |
| [SquareExteriorTransport](SquareExteriorTransport.lean) | 在零二次普通宽面上保留同一组严格价格。只要有限路径上常数宽始终非零，就能到达无穷外端，且一次普通宽和相关归一预算严格为正 |
| [InfiniteSquareActualPrices](InfiniteSquareActualPrices.lean)、[InfiniteSquareCubeReadout](InfiniteSquareCubeReadout.lean) | 把实际无穷外端变成开立方上的八条价格不等式。仅对应常数宽的预算允许等号 |
| [ZeroWidthCubeSignLCheck](EndpointCertificate/ZeroWidthCubeSignLCheck.lean)、[ZeroWidthCubeSignJCheck](EndpointCertificate/ZeroWidthCubeSignJCheck.lean)、[ZeroWidthChartLeafSound](EndpointCertificate/ZeroWidthChartLeafSound.lean) | 核验零常数宽端的两件精确换元恒等式，以及用 dyadic 子域覆盖和支持面严格 Bernstein 系数排除真实价格组合的判据 |
| [ZeroWidthCubeSignBVerified](EndpointCertificate/ZeroWidthCubeSignBVerified.lean)、[InfinitePackedPrimitive](EndpointCertificate/InfinitePackedPrimitive.lean) | 核验零常数宽的第三个原价格及无穷外端的八件去正因子整数表达式 |
| [DirectLastCayleyReadouts](DirectLastCayleyReadouts.lean) | 同一直接末词的原箱与真实宽给出首接触位置门及三个余根的严格乘积界 |
| [DirectLastPoleRatio](DirectLastPoleRatio.lean)、[OriginLastPoleRatio](OriginLastPoleRatio.lean) | 两个实际末词在同一五条下行恢复极点高度和源根窗，推出下谱二次余因子严格正定 |
| [LastWordHeightReadings](LastWordHeightReadings.lean)、[LastWordActualQuadrature](LastWordActualQuadrature.lean)、[LastWordUpperJets](LastWordUpperJets.lean) | 读出同一组七行高度、两处真实上触的一阶消失和带严格两原子比较的求积关系 |
| [LastWordCayleyRootReadouts](LastWordCayleyRootReadouts.lean)、[DirectResidualFirstContact](DirectResidualFirstContact.lean) | 原实际平方谱的两张 Cayley 读数及其乘积。在余共轭常数小于 1 的分支，由缺二次宽和实际首平方接触推出首接触频率严格超过余谱中心 |
| [DirectPhysicalWidthStationary](DirectPhysicalWidthStationary.lean) | 由同一物理普通宽的缺二次系数和三余根积界，得到平图余因子严格正且严格递减 |
| [ZeroWidthPackedSheet](EndpointCertificate/ZeroWidthPackedSheet.lean)、[ZeroWidthUpperLeftActual](EndpointCertificate/ZeroWidthUpperLeftActual.lean) | 精确整数同值、Bernstein 号网及闭相对面检查，已核验实际左上图的仿射常数比较 |
| [ZeroWidthPackedVerified](EndpointCertificate/ZeroWidthPackedVerified.lean) | 七张实际图覆盖零常数宽实双根面。两类价格组合逐叶核验，得到 `zeroConstantSquareExclusion` |
| [InfinitePackedVerified](EndpointCertificate/InfinitePackedVerified.lean) | 三张最大坐标图的实际整域证书，核验全部价格和宽边界，得到 `infiniteSquare_limit_exclusion` |
| [LastWordActualChord](LastWordActualChord.lean) | 同一组七个真实高度的三极点分解、两原子比较与两处真实上切的严格负加权余量 |
| [LastWordZeroConstantActualFlat](LastWordZeroConstantActualFlat.lean) | 两个原末词的零常数宽图保留同一五个接触零点与两处早根的角度界 |
| [DirectEndPricePositive](EndpointCertificate/DirectEndPricePositive.lean) | 直接末词式 (17) 的原有理多项式在闭参数范围内的整数系数核验，正的第二坐标提供严格正裕度 |
| [DirectLastActualChord](DirectLastActualChord.lean)、[OriginLastActualChord](OriginLastActualChord.lean) | 两个原始接触字在各自原箱的七行上纳入同一普通奇宽，得到同一参考二次式的严格上触弦不等式 |
| [LastWordEvenWitnessMotion](LastWordEvenWitnessMotion.lean) | 原偶角点的五个符号、三项实际留数及同一偶宽的两处晚下接触给出严格移动点比较 |
| [LastWordZeroConstantWitnesses](LastWordZeroConstantWitnesses.lean) | 原零端与原无穷端的零常数偶宽图均排除了短晚窗，保留原平方频率图和同一个实际接触见证 |
| [DirectEndLongWindow](DirectEndLongWindow.lean)、[OriginLastCompensationFromJets](OriginLastCompensationFromJets.lean) | 长窗的实际根距离与终端价格推出移动费用；由三次奇宽的两个实际切点推出严格交叉费用 |
| [OriginLastSmallWindow](OriginLastSmallWindow.lean) | 从填平后的实际末根符号及补偿后的严格晚间距推出余参数的闭域和末极点双侧界 |
| [LastWordZeroConstantLongReadout](LastWordZeroConstantLongReadout.lean)、[LastWordZeroConstantLongExclusion](LastWordZeroConstantLongExclusion.lean) | 同一实际长窗接触、填平晚偏量和末根严格区域进入 Bernstein 比值。两项费用经同一物理坐标返程，与实际严格弦矛盾 |
| [LastWordZeroConstantExclusions](LastWordZeroConstantExclusions.lean) | 完整排除原零端字及原无穷端字的零常数宽情形 |
| [DirectLastLargeProductExclusion](DirectLastLargeProductExclusion.lean)、[DirectLastProductReduction](DirectLastProductReduction.lean) | 同一原箱的三个下行价格接入大极点乘积费用，排除乘积至少为 `13 / 2` 的仿射和真三次宽 |
| [DirectLastHighOriginReadout](DirectLastHighOriginReadout.lean)、[DirectLastHalfOriginReadout](DirectLastHalfOriginReadout.lean) | 真实首价、原符号乘积和向左比较原点共同推出小乘积分支的物理原点参数小于二分之一 |
| [DirectLastAffineSmallReadout](DirectLastAffineSmallReadout.lean)、[DirectLastSmallPayment](DirectLastSmallPayment.lean) | 仿射平图的三个负余参数给出正且递减的余因子，包含常数宽边界。仿射和真三次两图保留两处原晚接触，并接入同一个短窗或长窗费用判据 |
| [DirectLastSmallProductExclusion](DirectLastSmallProductExclusion.lean)、[Main](../../Main.lean) | 原无穷端字的小极点乘积排除经同一物理上触见证完成。公开定理 `SPR.N7.robustSPR` 组装原七阶全称命题；[公理审计](../../Audit.lean)检查完整依赖链 |

| 零端末段 | 已形式化的接口 |
| --- | --- |
| [PowerBasis](EndpointCertificate/PowerBasis.lean)、[BernsteinCube](EndpointCertificate/BernsteinCube.lean) | 三变量有理幂系数的求值、逐轴 Bernstein 换基，以及闭立方上由非负控制网和八角严格正性推出多项式严格正 |
| [ZeroEnd](EndpointCertificate/ZeroEnd.lean) | 式 (20) 的两件实际多项式、闭参数域到闭立方的参数化、同一表达式的有理展开与实值求值恒等式 |
| [ZeroEndControls](EndpointCertificate/ZeroEndControls.lean)、[ZeroEndComplement](EndpointCertificate/ZeroEndComplement.lean) | 式 (20) 中 `A_*` 的完整 Bernstein 控制网和次数上界，以及原闭参数域上的严格正性 |
| [ZeroEndRatio](EndpointCertificate/ZeroEndRatio.lean) | 晚根估计到闭参数域的推理、两早根比较的分子恒等式和平方根下界，以及从两项正性到末段比较的代数桥接 |

[ZeroEndPackedPricePos](EndpointCertificate/ZeroEndPackedPricePos.lean) 已核验 `P_*` 在完整闭参数域上严格为正。[ZeroEndStrictRatio](EndpointCertificate/ZeroEndStrictRatio.lean) 合用两件符号和同一平方根下界，取得末段严格比值比较。零常数宽分支已将真实接触位置与普通奇宽费用接到该参数域。
