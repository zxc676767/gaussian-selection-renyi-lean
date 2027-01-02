# Lean 形式化进度

## 定理 25 的三维唯一性推广到全部阶数

三维下对每个 α > 1 及全部可行熵值，[极大分布除排列外唯一](Run18ThreeLevelResult.lean)。更强地，[宽度作为最大概率的函数严格拟凹](Run18ThreeLevelStrict.lean)。证明先[构造中间最大概率](Run18ThreeLevelInterpolate.lean)，再由定理 180 排除任一子区间的内部极小值。依赖已核验的解析与数值证书。端点符号判据及高维条款另计。

[18 条定理](ThreeLevel18.tsv) · [公理审计](ThreeLevel18Audit.lean)。运行 `lake build ThreeLevel18` 和 `lake env lean ThreeLevel18Audit.lean`。

## 定理 24 的逐弧并列上界

每条有效三值弧有 N 个不同驻点时，[最优角度数至多为 ⌈N/2⌉](Run18PhaseHalfResult.lean)，两侧均成立，不计排列。[相同宽度的两个角度之间必有驻点](Run18PhaseHalfBetween.lean)，所以连续两个驻点至多一个最优。该结果没有给出独立于输入的驻点数上界。

[10 条定理](PhaseHalf18.tsv) · [公理审计](PhaseHalf18Audit.lean)。运行 `lake build PhaseHalf18` 和 `lake env lean PhaseHalf18Audit.lean`。

## 定理 24 的局部绝对收敛判据

在低熵初始显式区间，Z = F/F′ [解析且满足 0 < Z(u) ≤ 3u](Run18PhaseInversePos.lean)，在零点可连续补值。带绝对收敛的[整组普通积分恒等式](Run18PhaseInverseResult.lean)等价于 Z′ 在该区间内任一指定正长度前缀上绝对可积。Z 的线性界本身不足以证明这一条件。

[4 条定理](PhaseInverse18.tsv) · [公理审计](PhaseInverse18Audit.lean)。运行 `lake build PhaseInverse18` 和 `lake env lean PhaseInverse18Audit.lean`。

## 定理 24 的绝对收敛等价条件

对所有连续可微权函数，[反正切修正项](Run18PhaseAbsWeight.lean)均绝对可积，包括奇异端点。[全部普通积分恒等式](Run18PhaseAbsResult.lean)的成立等价于低熵时无权相位核的绝对可积性。这里证明了等价关系，低熵标量条件仍待验证。

[7 条定理](PhaseAbs18.tsv) · [公理审计](PhaseAbs18Audit.lean)。运行 `lake build PhaseAbs18` 和 `lake env lean PhaseAbs18Audit.lean`。

## 定理 24 的宽度导数绝对可积性

[宽度导数](Run18PhaseVarResult.lean)在整个单位区间上绝对可积，积分等于真实顶点宽度之差。低熵时，[初始区间的每个前缀](Run18PhaseVarWidth.lean)上导数的绝对值积分等于对应宽度增量，包括均匀端点。相位核仍单列。

[8 条定理](PhaseVar18.tsv) · [公理审计](PhaseVar18Audit.lean)。运行 `lake build PhaseVar18` 和 `lake env lean PhaseVar18Audit.lean`。

## 定理 24 的弧上严格单调性

[单调性定理](Run18PhaseOrderResult.lean)证明在驻点残差严格同号的区间上，目标值随角度严格增减。低熵弧有显式初始递增区间。[两点判据](Run18PhaseOrderRise.lean)来自高斯对偶和凸函数切线，还给出[半开区间符号条件下的端点比较](Run18PhaseOrderSegments.lean)。

[9 条定理](PhaseOrder18.tsv) · [公理审计](PhaseOrder18Audit.lean)。运行 `lake build PhaseOrder18` 和 `lake env lean PhaseOrder18Audit.lean`。

## 定理 24 的内部重根补值

[连续延拓](Run18PhaseRemoveResult.lean)给出重数 r 的内部根上两个积分核的精确补值 1/(πr) 和 g(w)/(πr)。[对数导数的倒数](Run18PhaseRemoveInvert.lean)在此处斜率为 1/r，[目标函数沿弧的导数](Run18PhaseRemoveCritical.lean)为零。该结论覆盖每个连续可微权函数，奇异左端另计。

[11 条定理](PhaseRemove18.tsv) · [公理审计](PhaseRemove18Audit.lean)。运行 `lake build PhaseRemove18` 和 `lake env lean PhaseRemove18Audit.lean`。

## 定理 24 的广义积分分类

[分类定理](Run18PhaseExactResult.lean)以[广义积分计数](Run18PhaseExactAngles.lean)恢复全部带标签极值分布，以[广义积分矩](Run18PhaseExactMoment.lean)判定最优重数模式、每个有效标签的最优角度数和全部支撑数，含并列。使用精确实数比较。奇异左端的绝对收敛仍待证。

[15 条定理](PhaseExact18.tsv) · [公理审计](PhaseExact18Audit.lean)。运行 `lake build PhaseExact18` 和 `lake env lean PhaseExact18Audit.lean`。

## 定理 24 的全熵带权广义积分公式

对任意连续可微测试函数，[带权广义积分](Run18PhaseTraceResult.lean)等于所有不同内部驻点上的求和，也等于已核验的固定截点计算。证明确定了[原维度极限向量](Run18PhaseVertexConverge.lean)及[对应高斯宽度](Run18PhaseVertexResult.lean)，包括低熵两值顶点与临界熵均匀顶点。低熵端点相位核的绝对收敛仍待证。

[16 条定理](PhaseTrace18.tsv) · [公理审计](PhaseTrace18Audit.lean)。运行 `lake build PhaseTrace18` 和 `lake env lean PhaseTrace18Audit.lean`。

## 定理 24 的全熵广义相位积分

[从正截点到 1 的相位积分减一](Run18PhaseLimitResult.lean)在截点趋于零时收敛到不同内部驻点的个数，覆盖所有允许的重数和熵值。对低熵及临界熵给出[对数导数 1/(3u) 下界](Run18PhaseSlopeResult.lean)，有效区间显式。已核验广义积分极限，奇异端点的绝对收敛及带权公式仍单独追踪。

[18 条定理](PhaseLimit18.tsv) · [公理审计](PhaseLimit18Audit.lean)。运行 `lake build PhaseLimit18` 和 `lake env lean PhaseLimit18Audit.lean`。

## 定理 183 的任意有限维整数检验

[合并定理](Run18OrderFinalResult.lean)覆盖闭区间面积判据、空集合和边界极小点、全阶数最大直接下降幅度、指标求和式及二分查询上界，使用实际逐次积分。取得区间成本后，阈值 1 ≤ D ≤ n−2 时，[有序对扫描](Run18OrderScanResult.lean)恰用 n−D−1 次加法和 2(n−D−2) 次比较。计数采用精确实数运算，积分求值与实数判等本身的计算成本未计入。

[13 条定理](OrderFinal18.tsv) · [公理审计](OrderFinal18Audit.lean)。运行 `lake build OrderFinal18` 和 `lake env lean OrderFinal18Audit.lean`。

## 定理 183 的嵌套最小值和积分检验

[面积判据](Run18OrderMinResult.lean)逐层取有序对的最小值和闭矩形上的最小值，非空时两者均取到。空有序对集合的面积为零。[逐次积分](Run18OrderQuadResult.lean)在非退化矩形上算出最小值与 1 中较小者，即使唯一极小点是角点也成立。零值检验无需找出极小点。

[19 条定理](OrderQuad18.tsv) · [公理审计](OrderQuad18Audit.lean)。运行 `lake build OrderQuad18` 和 `lake env lean OrderQuad18Audit.lean`。

## 定理 183 的全阶数最大下降幅度与二分次数

[全阶数积分](Run18OrderAggregateResult.lean)保留仅在上端点出现的事件。[任意维度的最大直接下降幅度](Run18OrderDropResult.lean)等于面积为正的指标之和，候选值可用相邻阈值核对，覆盖零下降。[二分搜索](Run18OrderBisResult.lean)的查询记录不重复，每次阈值均在允许范围内，次数至多为 ⌈log₂(n−1)⌉。本批采用零点见证，嵌套最小值和内层运算次数另行核定。

[17 条定理](OrderBis18.tsv) · [公理审计](OrderBis18Audit.lean)。运行 `lake build OrderBis18` 和 `lake env lean OrderBis18Audit.lean`。

## 定理 183 的闭区间面积判据

[二重积分](Run18OrderHitResult.lean)严格为正，当且仅当指定闭区间内存在一次属于给定有序对集合的直接跳变。用[紧集投影](Run18OrderHitCompact.lean)证明可测性，并把[二重积分与二维体积](Run18OrderHitIntegral.lean)严格相等的证明接入。事件采用存在零点的写法，嵌套最小值与全阶数检验另行核对。

[16 条定理](OrderHit18.tsv) · [公理审计](OrderHit18Audit.lean)。运行 `lake build OrderHit18` 和 `lake env lean OrderHit18Audit.lean`。

## 定理 183 的区间积分和跳变条件

[实际成本差的积分](Run18OrderAreaResult.lean)对两端点及正阶数增量联合连续，且[固定熵时的阶数连续性](Run18OrderCostResult.lean)覆盖所有熵锚点。[两侧零积分](Run18OrderSidesForce.lean)迫使指定支撑数分别成为真实相邻支撑数。反过来，每次跳变都对应一个可共用同一见证的[开矩形](Run18OrderSidesResult.lean)。本批覆盖面积判据的局部论证。

[23 条定理](Order18.tsv) · [公理审计](Order18Audit.lean)。运行 `lake build Order18` 和 `lake env lean Order18Audit.lean`。

## 推论 181 与定理 176 · 完整端点分类及分组判据

[推论 181](Run18MassPhaseResult.lean)给出每个 α > 1 和内部熵值处的全部有序极小分布及其支撑数。[候选表](Run18MassListRows.lean)在各可行支撑数取右质量，在首个可行支撑数另取左质量。[判据](Run18MassBridgeChoice.lean)保留全部并列，按有序向量的集合去重。从支撑数 2 开始加权求和得到有符号跳变。[定理 176](Run18MassFloorResult.lean)的初始维数可推广到不超过环境维数的任意正整数。小维问题只需提供最小值和所有并列支撑数，熵超过该维数的对数时从下一支撑数开始求和。两项结果均使用精确实数积分和比较。

[40 条定理](Mass18.tsv) · [公理审计](Mass18Audit.lean)。运行 `lake build Mass18` 和 `lake env lean Mass18Audit.lean`。

## 给定熵下两个端点质量的长度公式

[左右超水平集长度](Run18MassCutLength.lean)分别恢复两支的质量，覆盖[均匀点处两支相合](Run18MassCutResult.lean)的情形。[幂和](Run18MassCutPower.lean)另按阶数 1+b 展开。

[13 条定理](MassCut18.tsv) · [公理审计](MassCut18Audit.lean)。运行 `lake build MassCut18` 和 `lake env lean MassCut18Audit.lean`。

## 高斯成本的正部积分公式

[成本公式](Run18MassCostResult.lean)对所有有限实偏移量绝对可积。[支撑价格处的接触条件](Run18MassCostEnvelope.lean)给出导数。超过偏移量的绝对值后被积函数恒为零。公式覆盖正负两支及均匀点。

[9 条定理](MassCost18.tsv) · [公理审计](MassCost18Audit.lean)。运行 `lake build MassCost18` 和 `lake env lean MassCost18Audit.lean`。

## 存在不等价极小分布的正熵值只有有限个

[分布层面的结论](Run18SameTieResult.lean)对每个固定的 α > 1 和每个非空有限维成立，排除仅因坐标置换产生的重复。[证明](Run18SameTieFinite.lean)分别处理不同支撑数和同一支撑数的两种情况。

[5 条定理](SameTie18.tsv) · [公理审计](SameTie18Audit.lean)。运行 `lake build SameTie18` 和 `lake env lean SameTie18Audit.lean`。

## 同一支撑数的两种端点形状只在有限个熵值处并列

对每个固定的 α > 1 和大于 2 的支撑数，[两种端点成本](Run18SameBranchResult.lean)在各自定义域的公共开区间内只有有限个交点。均匀端点处的解析匹配排除交点聚集。二点分布的两种写法只差一个排列。

[6 条定理](SameBranch18.tsv) · [公理审计](SameBranch18Audit.lean)。运行 `lake build SameBranch18` 和 `lake env lean SameBranch18Audit.lean`。

## 严格极小点两侧的解析匹配

[匹配映射](Run18MergerResult.lean)把充分小的正数送到与其相反数等高的正数。通过分解解析函数并反演导数非零的坐标，证明也覆盖二阶导数为零的情形。

[7 条定理](Merger18.tsv) · [公理审计](Merger18Audit.lean)。运行 `lake build Merger18` 和 `lake env lean Merger18Audit.lean`。

## 定理 182 · 每种跳变统计量只需一个积分

[正式陈述与增减计数](Run18TwinStatisticResult.lean)适用于所有非空有限维和正阶数增量 b。[截断成本差](Run18TwinLagArea.lean)给出左右时长。除有限个例外点外，[两者之和](Run18TwinSpanResult.lean)等于所在区间的全长。[归一化被积函数](Run18TwinMeanResult.lean)几乎处处等于有限个区间指示函数的加权和，对任意实值统计量可积。只有有限个跳变点处的取值会起作用。首段贡献零，之后每次直接变化恰好计入一次，末段延伸至 log n。两侧支撑数相同的孤立并列不计入。

[34 条定理](Twin18.tsv) · [公理审计](Twin18Audit.lean)。运行 `lake build Twin18` 和 `lake env lean Twin18Audit.lean`。

## 截断后的支撑成本差

[支撑成本差](Run18TwinDeficitBasic.lean)在截断后介于零和一之间，恰在对应支撑数获胜时为零。[Borel 可测性](Run18TwinDeficitResult.lean)包含孤立并列和不可行的支撑。

[4 条定理](TwinDeficit18.tsv) · [公理审计](TwinDeficit18Audit.lean)。运行 `lake build TwinDeficit18` 和 `lake env lean TwinDeficit18Audit.lean`。

## 连续两次跳变之间的常值性

[左右邻近的支撑数](Run18TwinPlateauWindow.lean)决定孤立并列点附近的支撑。[右侧支撑数](Run18TwinPlateauResult.lean)在没有实际跳变的连通区间内保持不变。

[4 条定理](TwinPlateau18.tsv) · [公理审计](TwinPlateau18Audit.lean)。运行 `lake build TwinPlateau18` 和 `lake env lean TwinPlateau18Audit.lean`。

## 指定熵处的支撑跳变量与方向

[直接变化点集有限](Run18TwinJumpIndex.lean)。[两个加权积分和之差](Run18TwinJumpResult.lean)等于左侧支撑数减右侧支撑数。正值表示下降，负值表示上升，没有实际变化的孤立并列给出零。

[7 条定理](TwinJump18.tsv) · [公理审计](TwinJump18Audit.lean)。运行 `lake build TwinJump18` 和 `lake env lean TwinJump18Audit.lean`。

## 用积分读出相邻支撑数

[单侧指示函数](Run18TwinReadSide.lean)在足够小的正距离内稳定。[两层积分和有限加权和](Run18TwinReadResult.lean)分别给出任意内部熵点左右的最优支撑数。

[5 条定理](TwinRead18.tsv) · [公理审计](TwinRead18Audit.lean)。运行 `lake build TwinRead18` 和 `lake env lean TwinRead18Audit.lean`。

## 可测的单侧判据

[某一支撑数未获胜的熵集合是 Borel 可测的](Run18TwinMeasureBasic.lean)。[两层指示函数积分](Run18TwinMeasureResult.lean)恢复所有在足够小的正距离内保持不变的判断。

[5 条定理](TwinMeasure18.tsv) · [公理审计](TwinMeasure18Audit.lean)。运行 `lake build TwinMeasure18` 和 `lake env lean TwinMeasure18Audit.lean`。

## 每个内部熵点的左右相邻支撑数

[去心邻域](Run18TwinSidesWindow.lean)避开有限例外集。[左右相邻最优支撑数集合](Run18TwinSidesResult.lean)各自只有一个元素，覆盖并列点和支撑阈值，左右可以不同。

[4 条定理](TwinSides18.tsv) · [公理审计](TwinSides18Audit.lean)。运行 `lake build TwinSides18` 和 `lake env lean TwinSides18Audit.lean`。

## 有限例外集之外的分段常值性

去掉[并列点和对数阈值](Run18TwinCellsBasic.lean)后，开熵范围中每个连通区间内的[最优支撑数唯一且恒定](Run18TwinCellsResult.lean)。

[7 条定理](TwinCells18.tsv) · [公理审计](TwinCells18Audit.lean)。运行 `lake build TwinCells18` 和 `lake env lean TwinCells18Audit.lean`。

## 唯一最优支撑数的局部稳定性

在对数阈值之外，[支撑可行性局部不变且可行成本连续](Run18TwinOpenSlots.lean)。[唯一获胜的支撑数](Run18TwinOpenResult.lean)在一个邻域内保持唯一。

[6 条定理](TwinOpen18.tsv) · [公理审计](TwinOpen18Audit.lean)。运行 `lake build TwinOpen18` 和 `lake env lean TwinOpen18Audit.lean`。

## 每个固定阶数下不同最优支撑数的并列只出现有限次

对每个非空有限维和任意 α>1，[允许不同支撑数的极小分布同时获胜的正熵值只有有限多个](Run18TwinTiesResult.lean)。[统一初段](Run18TwinTiesBasic.lean)消除了正熵下界。此处比较不同支撑数，同一支撑数下不同排序分布之间的并列还需要单独处理。

[5 条定理](TwinTies18.tsv) · [公理审计](TwinTies18Audit.lean)。运行 `lake build TwinTies18` 和 `lake env lean TwinTies18Audit.lean`。

## 原支撑成本的两两交点

[带符号偏移](Run18TwinSlotsRay.lean)覆盖较小支撑行的非均匀分支。对任意两个不同支撑数，[原成本表](Run18TwinSlotsResult.lean)在正熵下界以上的共同可行区间中只有有限多个相等点，包含较小支撑的均匀端点。

[3 条定理](TwinSlots18.tsv) · [公理审计](TwinSlots18Audit.lean)。运行 `lake build TwinSlots18` 和 `lake env lean TwinSlots18Audit.lean`。

## 任意正熵下界以上的有限性

[二点比较](Run18TwinAnchorBinary.lean)处理二标签端点，[反射和尾部分离](Run18TwinAnchorTail.lean)为所有情况提供非恒等的证明。[与更大支撑右分支相等的熵值](Run18TwinAnchorResult.lean)在任意正熵下界以上只有有限多个。

[7 条定理](TwinAnchor18.tsv) · [公理审计](TwinAnchor18Audit.lean)。运行 `lake build TwinAnchor18` 和 `lake env lean TwinAnchor18Audit.lean`。

## 穿过均匀点的解析比较

[整条带符号偏移曲线](Run18TwinCompareRange.lean)的熵落在较大支撑右分支的开区间中。[紧区间零点有限性](Run18TwinCompareResult.lean)在这一步仍以差函数至少有一个非零值为前提。

[6 条定理](TwinCompare18.tsv) · [公理审计](TwinCompare18Audit.lean)。运行 `lake build TwinCompare18` 和 `lake env lean TwinCompare18Audit.lean`。

## 靠近下端点时的严格分离

[割线估计](Run18TwinTailSlope.lean)推出与任一在 log k 处解析的成本相比，[收益差在尾部严格递减](Run18TwinTailResult.lean)，最终不再为零。这不要求开分支包含端点。

[3 条定理](TwinTail18.tsv) · [公理审计](TwinTail18Audit.lean)。运行 `lake build TwinTail18` 和 `lake env lean TwinTail18Audit.lean`。

## 二值收益的割线估计

对非负偏移 x < y，[支撑价格](Run18TwinSecantDual.lean)给出[与重数无关的估计](Run18TwinSecantResult.lean)。收益下降量乘 α 至少等于幂和增量乘 x。

[6 条定理](TwinSecant18.tsv) · [公理审计](TwinSecant18Audit.lean)。运行 `lake build TwinSecant18` 和 `lake env lean TwinSecant18Audit.lean`。

## 两种朝向的常规熵坐标

偏移为正时，[熵的导数严格为负](Run18TwinInverseEntropy.lean)。结合[局部解析反演](Run18TwinInverseLocal.lean)，得到[原二值成本](Run18TwinInverseResult.lean)在整个开熵区间内实解析。

[7 条定理](TwinInverse18.tsv) · [公理审计](TwinInverse18Audit.lean)。运行 `lake build TwinInverse18` 和 `lake env lean TwinInverse18Audit.lean`。

## 带符号偏移的二值熵

[反射后的熵](Run18TwinLevelBase.lean)在零偏移处恢复均匀熵。每条正半轴上的[尺度方程和端点极限](Run18TwinLevelResult.lean)把收益与对应熵的原始成本联系起来。

[10 条定理](TwinLevel18.tsv) · [公理审计](TwinLevel18Audit.lean)。运行 `lake build TwinLevel18` 和 `lake env lean TwinLevel18Audit.lean`。

## 穿过均匀分布的解析延拓

[反射](Run18TwinRaySymmetry.lean)交换两组标签。[带符号偏移的实解析收益](Run18TwinRayResult.lean)因此能在同一条实轴上表示两个方向，并在偏移为零时保持解析。

[6 条定理](TwinRay18.tsv) · [公理审计](TwinRay18Audit.lean)。运行 `lake build TwinRay18` 和 `lake env lean TwinRay18Audit.lean`。

## 公共初段上的严格支撑比较

[同一门槛](Run18StartSupportMono.lean)适用于从三到给定上限的全部维数，以及不低于给定下界且该下界大于一的所有阶数。在这个正熵初段上，[支撑数大于二的可行分布](Run18StartSupportResult.lean)成本都严格高于二点极小值。

[5 条定理](StartSupport18.tsv) · [公理审计](StartSupport18Audit.lean)。运行 `lake build StartSupport18` 和 `lake env lean StartSupport18Audit.lean`。

## 低熵初段的显式保证

[门槛](Run18StartBandRate.lean)严格介于零和 log 2 之间。对所有 α>1 和维数至少为三的情形，[门槛以下的正熵区间](Run18StartBandResult.lean)上极小分布为二点支撑，极大分布为满支撑，极大值的两个停止层数都等于一。

[4 条定理](StartBand18.tsv) · [公理审计](StartBand18Audit.lean)。运行 `lake build StartBand18` 和 `lake env lean StartBand18Audit.lean`。

## 从固定积分端点求出全部最优支撑数

[逐行计数](Run18AnglePivotCount.lean)只使用积分端点明确的加权矩。[最优支撑数集合](Run18AnglePivotResult.lean)对极大值和极小值都成立，覆盖所有非空维数和并列情形。

[6 条定理](AnglePivot18.tsv) · [公理审计](AnglePivot18Audit.lean)。运行 `lake build AnglePivot18` 和 `lake env lean AnglePivot18Audit.lean`。

## 积分下限只依赖输入的加权矩

[逐行公式](Run18AngleTraceRow.lean)对所有连续可微的测试函数成立。[带符号幂和](Run18AngleTraceResult.lean)的积分端点只用输入确定，覆盖合并面熵、空驻点行和并列。

[3 条定理](AngleTrace18.tsv) · [公理审计](AngleTrace18Audit.lean)。运行 `lake build AngleTrace18` 和 `lake env lean AngleTrace18Audit.lean`。

## 每行一次角度计数积分的全维分类

[新版解集定理](Run18AngleTableResult.lean)覆盖每个 `n ≥ 1`、`α > 1` 和 `0 ≤ h ≤ log n`，精确给出全部最大与最小分布及并列。[角度列表](Run18AngleTableAngles.lean)先用一次相位积分计数，再用有界积分按序提取。低熵时所有相位求值都从显式正截点或更靠右的位置开始。仍需实数精确比较和径向积分。

[5 条定理](AngleTable18.tsv) · [公理审计](AngleTable18Audit.lean)。运行 `lake build AngleTable18` 和 `lake env lean AngleTable18Audit.lean`。

## 有序角度只需安全区间内的积分

[截点恒等式](Run18AngleRankResult.lean)将 `C(t)` 替换为 `C(max(a,t))`，其中 `a` 由输入确定。每个整数阈值的判定和相应的有序角度均保持不变。

[3 条定理](AngleRank18.tsv) · [公理审计](AngleRank18Audit.lean)。运行 `lake build AngleRank18` 和 `lake env lean AngleRank18Audit.lean`。

## 每行一次相位积分和一次取整

[精确根数](Run18AngleCountResult.lean)为 `⌈∫ₐ¹ R⌉ − 1`。当熵高于 `log(k+l)` 时取 `a = 0`，其余取 `a = δ(α,k+l+m)`。已核验区间可积性。计数无需嵌套积分或预先求根，基于 [Hungerbühler–Wasem 方法](https://arxiv.org/abs/1808.09690)，用向上取整处理端点修正。低熵从零开始的原式仍待核验。

[5 条定理](AngleCount18.tsv) · [公理审计](AngleCount18Audit.lean)。运行 `lake build AngleCount18` 和 `lake env lean AngleCount18Audit.lean`。

## 固定阶数的全维统一角度下界

[统一下界](Run18AngleCutResult.lean)用已证秩上界代替实际支撑大小。固定 `α > 1` 后，所有维数及所有 `h ≤ log(k+l)` 的三值驻点都避开同一个正长度左端区间。该界可能很小。

[4 条定理](AngleCut18.tsv) · [公理审计](AngleCut18Audit.lean)。运行 `lake build AngleCut18` 和 `lake env lean AngleCut18Audit.lean`。

## 无三值驻点的显式区间

令 `r=k+l+m`。[显式下界](Run18AngleFloorResult.lean)给出 `δ(α,r) = min(α−1,1) Φ(−2U(α−1))^(r−1)/2`。当 `h ≤ log(k+l)` 时，每个三值驻点都满足 `u > m δ(α,r)`。此结论也适用于未获胜的候选解。

[3 条定理](AngleFloor18.tsv) · [公理审计](AngleFloor18Audit.lean)。运行 `lake build AngleFloor18` 和 `lake env lean AngleFloor18Audit.lean`。

## 低熵时驻点角度的质量下界

[标量不等式](Run18AngleBoundResult.lean)对满足归一化、驻点方程与 `h ≤ log(K+L)` 的三种正概率 `a>b>c` 及重数 `K,L,M` 证明 `u > min(α−1,1) M c`。其中 `M c` 是最小一组的总概率。证明结合最大概率下界与伯努利不等式。

[6 条定理](AngleBound18.tsv) · [公理审计](AngleBound18Audit.lean)。运行 `lake build AngleBound18` 和 `lake env lean AngleBound18Audit.lean`。

## 符号积分恢复全部带标签极值解

[双向等价定理](Run18ScaleWinsResult.lean)覆盖所有有限 `n ≥ 1`、`α > 1`、闭熵区间、两种极值和全部并列。均匀项直接计算，其他情形在生成角度、恢复概率与目标值时均使用符号积分。构造使用精确实数积分，低熵分支仍采用嵌套计数。

[4 条定理](ScaleWins18.tsv) · [公理审计](ScaleWins18Audit.lean)。运行 `lake build ScaleWins18` 和 `lake env lean ScaleWins18Audit.lean`。

## 以符号积分计算所有候选标签

[候选表](Run18ScaleTableResult.lean)在角度方程的每次求值中使用符号积分计算半径，并用相位积分生成候选角。计数覆盖两种情况，熵不超过 `log(k+l)` 时采用有界嵌套积分。

[7 条定理](ScaleTable18.tsv) · [公理审计](ScaleTable18Audit.lean)。运行 `lake build ScaleTable18` 和 `lake env lean ScaleTable18Audit.lean`。

## 高斯熵约束下的符号积分反演

[第 24 项的径向公式](Run18ScaleOrbitResult.lean)已对 `α > 1`、`log k < h < log(k+l+m)`、正外侧重数和 `0 < u < 1` 验证。符号积分可积并还原唯一半径，包括 `l = 0`、`u = 1/2` 的两值情形。低熵下未截断角度积分的收敛性仍待形式化。

[6 条定理](ScaleOrbit18.tsv) · [公理审计](ScaleOrbit18Audit.lean)。运行 `lake build ScaleOrbit18` 和 `lake env lean ScaleOrbit18Audit.lean`。

## 开区间上的精确反演

[符号积分公式](Run18ScaleLocateResult.lean)在所列正则性和增长条件下还原正单根的半径。核函数区间可积，修正函数在交点处导数为零。核函数只需在开区间内逐点相等。

[4 条定理](ScaleLocate18.tsv) · [公理审计](ScaleLocate18Audit.lean)。运行 `lake build ScaleLocate18` 和 `lake env lean ScaleLocate18Audit.lean`。

## 跨过无穷远的二阶连续可微延拓

[紧化剖面](Run18ScaleCompactResult.lean)及其导数在 `t=1` 处连续可微，两阶导数在此为零。[斜率公式](Run18ScaleCompactSlope.lean)保留原点斜率，并从正半径处的导数严格正性推出闭区间上的严格单调性。

[7 条定理](ScaleCompact18.tsv) · [公理审计](ScaleCompact18Audit.lean)。运行 `lake build ScaleCompact18` 和 `lake env lean ScaleCompact18Audit.lean`。

## 开区间内的链式法则

[两阶导数](Run18ScaleChainFirst.lean)分别为 `p′(d)(1+d)²` 和 `p″(d)(1+d)⁴ + 2p′(d)(1+d)³`，后者在 `t < 1` 时[连续](Run18ScaleChainResult.lean)。

[3 条定理](ScaleChain18.tsv) · [公理审计](ScaleChain18Audit.lean)。运行 `lake build ScaleChain18` 和 `lake env lean ScaleChain18Audit.lean`。

## 平坦端点的常值延拓

[常值延拓](Run18ScaleGlueResult.lean)在导数趋于零时连续可微，并给出导数函数的明确表达，便于再次延拓。此法属于经典分析，[已有更一般的分段拼接论证](https://github.com/qinz1yang/differential-geometry/blob/260d78bde1734eea2c25ed8b015c254d680f481f/DifferentialGeometry/Analysis/Calculus/Derivative/Gluing.lean)也使用 Mathlib 的单侧延拓定理。

[9 条定理](ScaleGlue18.tsv) · [公理审计](ScaleGlue18Audit.lean)。运行 `lake build ScaleGlue18` 和 `lake env lean ScaleGlue18Audit.lean`。

## 紧化右端的导数极限

[端点估计](Run18ScaleLimitResult.lean)证明 `d = t/(1-t)` 时，两阶导数的链式法则表达式在 `t ↑ 1` 时都趋于零。六次幂衰减乘以 `(1+d)^k` 后仍趋于零，其中 `k` 为任意不超过 5 的自然数。

[5 条定理](ScaleLimit18.tsv) · [公理审计](ScaleLimit18Audit.lean)。运行 `lake build ScaleLimit18` 和 `lake env lean ScaleLimit18Audit.lean`。

## 径向导数严格为正

[严格导数界](Run18ScaleStrictResult.lean)覆盖所有 `d > 0`、`α > 1` 及 `[0,1]` 中的方向。中间组为空时，先去除该项，再利用两端概率导数的平衡恒等式。

[2 条定理](ScaleStrict18.tsv) · [公理审计](ScaleStrict18Audit.lean)。运行 `lake build ScaleStrict18` 和 `lake env lean ScaleStrict18Audit.lean`。

## 等概率处的导数消去

[原点恒等式](Run18ScaleOriginResult.lean)通过对总质量求导并使用各组概率相等得到，包含两组情形。[FourQubitEntropy](https://github.com/cmbant/qubit-entropy/blob/e11408895c80843ba5715b80afe0d7e9ebdb82d1/lean/FourQubitEntropy/RenyiSingleCrossing.lean) 在四点向量的另一目标函数上也使用变分论证。

[2 条定理](ScaleOrigin18.tsv) · [公理审计](ScaleOrigin18Audit.lean)。运行 `lake build ScaleOrigin18` 和 `lake env lean ScaleOrigin18Audit.lean`。

## 所有分组的径向正则性

[完整幂和](Run18ScaleSmoothResult.lean)在实轴上解析，当 `d → +∞` 时两阶导数均为 `O(d⁻⁶)`。结论允许任意 `α > 1` 和实方向。两端重数为正，中间重数可以为零，此时单独处理整个中间项。

[8 条定理](ScaleSmooth18.tsv) · [公理审计](ScaleSmooth18Audit.lean)。运行 `lake build ScaleSmooth18` 和 `lake env lean ScaleSmooth18Audit.lean`。

## 任意实方向的高斯乘积概率

[幂函数剖面](Run18ScaleMixResult.lean)在整条实线上解析，一阶、二阶导数具有六次幂衰减。允许任意实方向和零重数，概率由高斯分布函数乘积对标准正态密度的积分给出。

[4 条定理](ScaleMix18.tsv) · [公理审计](ScaleMix18Audit.lean)。运行 `lake build ScaleMix18` 和 `lake env lean ScaleMix18Audit.lean`。

## 任意接近一的实数阶幂

[衰减传递](Run18ScalePowerResult.lean)对每个 `α > 1` 证明 `0 < p ≤ 1` 下 `p^α` 的一阶与二阶导数均保持六次幂衰减。用 `(p′)²/p` 的估计处理小概率，无需设定正截断值。

[5 条定理](ScalePower18.tsv) · [公理审计](ScalePower18Audit.lean)。运行 `lake build ScalePower18` 和 `lake env lean ScalePower18Audit.lean`。

## 小概率下的局部 Glaeser 型估计

[证明](Run18ScaleSquareResult.lean)由非负性和局部导数界给出 `d ≥ 2` 时的 `d⁶ (p′)² ≤ D p`。Glaeser 型方法已有研究，[Vlasov](https://github.com/matthewrosenzweigwork-max/Vlasov/blob/7d282e94a3e264c97d28530794416c5dd53e1373/Mean-field%20limit/Kinetic-Riesz/Lean/KineticRiesz/Impl/LaneB/Glaeser.lean) 中也有另一项 Lean 应用。

[5 条定理](ScaleSquare18.tsv) · [公理审计](ScaleSquare18Audit.lean)。运行 `lake build ScaleSquare18` 和 `lake env lean ScaleSquare18Audit.lean`。

## 积分后的径向导数衰减

[高斯乘积概率](Run18ScaleEvalResult.lean)的一阶与二阶径向导数在 d≠0 时绝对值均不超过 C/|d|⁶，常数依赖方向和重数。证明通过有界连续函数空间中的解析族及连续线性高斯积分完成。

[6 条定理](ScaleEval18.tsv) · [公理审计](ScaleEval18Audit.lean)。运行 `lake build ScaleEval18` 和 `lake env lean ScaleEval18Audit.lean`。

## 任意方向上的平移高斯分布函数

[三组因子的乘积](Run18ScaleShiftResult.lean)满足 `ScaleJet18` 的估计，含一阶和二阶径向导数的六次幂衰减。方向分量允许正、负及零。固定方向和重数后，估计对全部半径一致。

[7 条定理](ScaleShift18.tsv) · [公理审计](ScaleShift18Audit.lean)。运行 `lake build ScaleShift18` 和 `lake env lean ScaleShift18Audit.lean`。

## 有限乘积与幂的二阶导数控制

[有限幂和乘积](Run18ScaleJetResult.lean)保持一阶与二阶导数的六次幂衰减界，允许三个重数中有零。[两因子乘积](Run18ScaleJetMul.lean)使用显式常数 A+B+2AB。

[9 条定理](ScaleJet18.tsv) · [公理审计](ScaleJet18Audit.lean)。运行 `lake build ScaleJet18` 和 `lake env lean ScaleJet18Audit.lean`。

## 高斯径向导数的可积上界

[六次幂估计](Run18ScaleEnvelopeResult.lean)说明对任意非零平移速度 a，d⁶(1+|t+ad|)φ(t+ad) 由 M(a)(1+t⁶) 控制，后者对标准高斯分布可积。证明使用八次幂的密度估计，常数未作最优化。

[8 条定理](ScaleEnvelope18.tsv) · [公理审计](ScaleEnvelope18Audit.lean)。运行 `lake build ScaleEnvelope18` 和 `lake env lean ScaleEnvelope18Audit.lean`。

## 带明确前提的修正径向积分

[符号积分](Run18ScaleSignResult.lean)给出 [0,1] 上严格递增残差的唯一简单零点，假设残差及其导数均为 C¹ 且端点导数为零。证明包括可积性与修正函数在过零点处导数为零。对紧化高斯幂和应用该定理还需验证端点估计。

[7 条定理](ScaleSign18.tsv) · [公理审计](ScaleSign18Audit.lean)。运行 `lake build ScaleSign18` 和 `lake env lean ScaleSign18Audit.lean`。

## 由相位矩判定最优重数和支撑数

[每行获胜角的个数](Run18PhasePivotCount.lean)以及[全部最优支撑数](Run18PhasePivotResult.lean)由相位矩和有限次对称消元给出，覆盖两端极值、不可行行、并列和熵端点。低熵时用正截点计算加权矩。

[6 条定理](PhasePivot18.tsv) · [公理审计](PhasePivot18Audit.lean)。运行 `lake build PhasePivot18` 和 `lake env lean PhasePivot18Audit.lean`。

## 全部熵值下的加权相位矩

[任意阶带符号幂和](Run18PhaseTrimResult.lean)与有限驻点表相等。h ≤ log(k+l) 时，[正截点](Run18PhaseTrimRow.lean)取最小驻点角的一半，空行取 1/2。[尾区间积分](Run18PhaseTrimTrace.lean)加边值修正可计算任意 C¹ 测试函数的和。原文低熵时不截断的积分公式仍待形式化。

[5 条定理](PhaseTrim18.tsv) · [公理审计](PhaseTrim18Audit.lean)。运行 `lake build PhaseTrim18` 和 `lake env lean PhaseTrim18Audit.lean`。

## 含两端高斯顶点修正的加权积分

[原文加权公式](Run18PhaseMomentResult.lean)在 h > log(k+l) 时等于互异驻点角上的和，允许对目标值施加任意 C¹ 测试函数。证明包含绝对可积性、链式法则和两个合并顶点的取值。[截取尾区间的公式](Run18PhaseMomentRow.lean)也适用于位于全部驻点之前的正截点。

[4 条定理](PhaseMoment18.tsv) · [公理审计](PhaseMoment18Audit.lean)。运行 `lake build PhaseMoment18` 和 `lake env lean PhaseMoment18Audit.lean`。

## 角度目标函数与合并顶点的取值

[高斯宽度](Run18PhaseWidthResult.lean)在 1 处解析延拓，取值为后两组相并的顶点宽度。h > log(k+l) 时它也能延拓到 0，取值为前两组相并的顶点宽度。这些等式给出了加权积分的端点值。

[5 条定理](PhaseWidth18.tsv) · [公理审计](PhaseWidth18Audit.lean)。运行 `lake build PhaseWidth18` 和 `lake env lean PhaseWidth18Audit.lean`。

## 由相位积分给出任意有限维极值解全集

[所有带标号分布](Run18PhaseAllResult.lean)覆盖 n ≥ 1、α > 1 和 0 ≤ h ≤ log n 的两端极值，保留全部并列。[三层驻点计数](Run18PhaseAllCount.lean)在 h > log(k+l) 时采用全区间相位积分，其余情况采用正下限的尾积分。[候选表](Run18PhaseAllIndex.lean)使用降序相位阈值积分和直接径向积分。原文低熵端点收敛性与带修正项的径向恒等式仍需单独核验。算法使用精确实数积分与比较。

[8 条定理](PhaseAll18.tsv) · [公理审计](PhaseAll18Audit.lean)。运行 `lake build PhaseAll18` 和 `lake env lean PhaseAll18Audit.lean`。

## 仅使用正下限的相位积分计数

[嵌套公式](Run18PhaseCapResult.lean)假设 F 在 (0,1] 上解析、F(1)=0 且内部零点有限。经边值修正的尾积分 D(v) 给出 v 右侧的零点数。对 0<t<1，满足 D(v)>t/(1−t) 的 v 集合长度为正，当且仅当 t<N/(1+N)。外层积分得到 N/(1+N)，从而恢复 N，含 N=0。[第一个零输出](Run18PhaseCapStop.lean)出现在阈值 N+1。计数无需假设原相位核在 0 附近可积。

[8 条定理](PhaseCap18.tsv) · [公理审计](PhaseCap18Audit.lean)。运行 `lake build PhaseCap18` 和 `lake env lean PhaseCap18Audit.lean`。

## 高斯驻点弧上的精确相位排序

对每个允许的三层重数模式，[阈值积分](Run18PhaseRowRank.lean)严格降序恢复驻点角。[得到的有限集合](Run18PhaseRowResult.lean)在全部允许的熵值上都等于此前的直接积分构造。h > log(k+l) 时，[全区间积分减一](Run18PhaseRowCount.lean)等于驻点个数。其余熵值在本批中沿用独立计数确定循环上限。

[10 条定理](PhaseRow18.tsv) · [公理审计](PhaseRow18Audit.lean)。运行 `lake build PhaseRow18` 和 `lake env lean PhaseRow18Audit.lean`。

## 高斯三层弧上的解析延拓

[延拓函数](Run18PhaseChartResult.lean)在 (0,1) 上与高斯驻点残差乘 u(1−u) 相等。对正重数 k,l,m 和 log k < h < log(k+l+m)，它在右端 1 解析。若另有 h > log(k+l)，则在左端 0 也解析。[内部零点集](Run18PhaseChartInterior.lean)恰是全部驻点角。

[8 条定理](PhaseChart18.tsv) · [公理审计](PhaseChart18Audit.lean)。运行 `lake build PhaseChart18` 和 `lake env lean PhaseChart18Audit.lean`。

## 相位阈值积分按降序取出零点

[排序公式](Run18PhaseRankResult.lean)。设 F 在 (0,1] 上解析，F(1)=0，内部零点有限。对 1 ≤ j ≤ N，集合 {v ∈ (0,1) | ∫ᵥ¹ R > j} 的长度就是恰有 j−1 个更大零点的唯一零点，结果严格递减。排序步骤无需左端点的正则性。

[9 条定理](PhaseRank18.tsv) · [公理审计](PhaseRank18Audit.lean)。运行 `lake build PhaseRank18` 和 `lake env lean PhaseRank18Audit.lean`。

## 实零点的积分计数与加权求和

设 F 在 [a,b] 的邻域解析，两端为零，并在区间内某点非零。[R 的积分减一](Run18PhaseSumCount.lean)给出互异内部零点数。对任意 C¹ 权函数 g，[加权积分](Run18PhaseSumTrace.lean)减去端点权重的平均值等于所有内部零点处 g 值之和。证明包含有限性与可积性。计数方法见 [Hungerbühler 和 Wasem 定理 2.4](https://arxiv.org/abs/1808.09690)。左端奇异时仍需额外分析。

[7 条定理](PhaseSum18.tsv) · [公理审计](PhaseSum18Audit.lean)。运行 `lake build PhaseSum18` 和 `lake env lean PhaseSum18Audit.lean`。

## 相邻零点之间的加权相位积分

[分段恒等式](Run18PhaseCellResult.lean)适用于闭区间 [a,b] 上解析且在开区间内无零点的 F 和任意 C¹ 权函数 g。被积函数 gR − g′θ 可积，积分为 g(a)θ(a+) − g(b)θ(b−)，允许任一端点为重零点。

[7 条定理](PhaseCell18.tsv) · [公理审计](PhaseCell18Audit.lean)。运行 `lake build PhaseCell18` 和 `lake env lean PhaseCell18Audit.lean`。

## 相位的单侧边值和求导

[两侧 C¹ 延拓](Run18PhaseArcResult.lean)在每个孤立实解析零点分别给出 −1/2、1/2。[在非零点](Run18PhaseArcDiff.lean)相位导数恰为 −R。这一步形式化了 [Hungerbühler 和 Wasem 定理 2.4](https://arxiv.org/abs/1808.09690) 的局部相位论证。

[7 条定理](PhaseArc18.tsv) · [公理审计](PhaseArc18Audit.lean)。运行 `lake build PhaseArc18` 和 `lake env lean PhaseArc18Audit.lean`。

## 孤立零点的解析分解

[局部对数导数](Run18PhaseLogResult.lean)。在实解析函数的孤立零点 a 附近，F′/F 等于 1/((x−a)q(x))，其中 q 解析，q(a) 等于重数的倒数。点 a 处的等式使用 Lean 的除零约定。本节为 [Hungerbühler 和 Wasem 定理 2.4](https://arxiv.org/abs/1808.09690) 的相位论证作准备。

[6 条定理](PhaseLog18.tsv) · [公理审计](PhaseLog18Audit.lean)。运行 `lake build PhaseLog18` 和 `lake env lean PhaseLog18Audit.lean`。

## 带标号极值解的精确计数

[总数和各支撑数下的计数](Run18LabelTotalResult.lean)等于原问题极大或极小解集的基数，覆盖 n ≥ 1、α > 1 和 0 ≤ h ≤ log n。按互不相交的重数模式求和，保留所有并列解。公式使用精确实数积分和比较。

[6 条定理](LabelTotal18.tsv) · [公理审计](LabelTotal18Audit.lean)。运行 `lake build LabelTotal18` 和 `lake env lean LabelTotal18Audit.lean`。

## 任意模式的带标号最优分布数

[每行的带标号最优分布数](Run18LabelOrbitResult.lean)等于积分得到的获胜角度数乘三个组合数的乘积。证明把该行分为互不相交的置换轨道，也覆盖只有一个正质量的均匀分布和所有不合法的行。

[9 条定理](LabelOrbit18.tsv) · [公理审计](LabelOrbit18Audit.lean)。运行 `lake build LabelOrbit18` 和 `lake env lean LabelOrbit18Audit.lean`。

## 三组有序质量的标号数

三个严格有序的正质量分别占 $k,l,m$ 个坐标，其余坐标为零。[不同的标号分布数](Run18LabelBlockResult.lean)为 $\binom nk\binom{n-k}l\binom{n-k-l}m$。这是初等组合计数，允许空组，每个分布只计一次。

[8 条定理](LabelBlock18.tsv) · [公理审计](LabelBlock18Audit.lean)。运行 `lake build LabelBlock18` 和 `lake env lean LabelBlock18Audit.lean`。

## 有界消元给出所有极值模式与支撑数

对任意正维数、$\alpha>1$ 和可行熵，[零值判定覆盖所有重数三元组](Run18PivotRowsResult.lean)，包括不可能出现的组合。[有限整数循环得到全部支撑数](Run18PivotRowsSupport.lean)，极大和极小均成立。计算使用积分给出的总数和有限幂和，消元轮数有界。该精确实数公式不提供浮点误差保证，原稿的相位公式仍需另证。

[9 条定理](PivotRows18.tsv) · [公理审计](PivotRows18Audit.lean)。运行 `lake build PivotRows18` 和 `lake env lean PivotRows18Audit.lean`。

## 有限步对称消元计算符号差

对 $n$ 阶实方阵，[二次型的正负惯性指数之差](Run18PivotSigResult.lean)可以通过两次有界消元计算，分别对矩阵及其相反数计正主元，每次至多投影 $n$ 轮。证明构造达到计数的正定子空间，并用另一个线性映射控制全部正定子空间的维数。这里使用精确实数比较，相关工作见 [NLAlib](https://github.com/NLA-lib/NLAlib/blob/2234552c8804a84e625c10eb3fa7c36151549fd2/NLAlib/Matrix/Spectral/InertiaElimination.lean)。

[12 条定理](Pivot18.tsv) · [公理审计](Pivot18Audit.lean)。运行 `lake build Pivot18` 和 `lake env lean Pivot18Audit.lean`。

## 有界主元搜索

对 $n$ 维实对称双线性型，[按顺序检查 $n^2$ 个标准基向量的两两和](Run18PivotChoiceResult.lean)，能找出二次型取值非零的方向，或证明该双线性型恒为零。对角线全零的情形也适用。

[8 条定理](PivotChoice18.tsv) · [公理审计](PivotChoice18Audit.lean)。运行 `lake build PivotChoice18` 和 `lake env lean PivotChoice18Audit.lean`。

## 对称消元的秩界

[每个非零主元的投影步骤](Run18PivotFormResult.lean)将二次型分为带符号的平方项与对称余项，核维数严格增加，剩余步骤预算可减一。这是经典线性代数论证，相关 Lean 惯性指数工作见 [NLAlib](https://github.com/NLA-lib/NLAlib/blob/2234552c8804a84e625c10eb3fa7c36151549fd2/NLAlib/Matrix/Spectral/InertiaElimination.lean)。

[10 条定理](PivotForm18.tsv) · [公理审计](PivotForm18Audit.lean)。运行 `lake build PivotForm18` 和 `lake env lean PivotForm18Audit.lean`。

## 用积分幂和判定高斯极值模式

对任意正维数、阶数大于一、可行熵和合法重数行，[公式给出全部获胜角度的个数](Run18NewtonRowsResult.lean)，极大、极小均成立。计数为正当且仅当有相应模式的最优分布。全表和各行的幂和都来自积分，无需输入驻点或最优值。此处使用精确定积分、比较和符号差，尚未认证数值舍入或论文中另一种相位积分。

[10 条定理](NewtonRows18.tsv) · [公理审计](NewtonRows18Audit.lean)。运行 `lake build NewtonRows18` 和 `lake env lean NewtonRows18Audit.lean`。

## 两个有限幂和向量给出精确计数

对大小为 $M$ 的实数族及其大小为 $N$ 的子族，[子族中获胜指标的个数](Run18NewtonMomResult.lean)只需输入两个有限向量，分别是从一阶到 $M$ 阶、从一阶到 $N$ 阶的幂和。多项式取余处理全部高阶项，允许空族和重值。公式使用精确的正惯性指数。

[6 条定理](NewtonMom18.tsv) · [公理审计](NewtonMom18Audit.lean)。运行 `lake build NewtonMom18` 和 `lake env lean NewtonMom18Audit.lean`。

## 有限阶幂和恢复候选多项式

对已知大小为 $M$ 的实数族，经过 $M$ 轮同时代入，[前 $M$ 个正阶幂和恢复首一候选多项式](Run18NewtonPolyResult.lean)，允许重复值和空族。本步使用 mathlib 中的 Newton 恒等式和韦达公式，相关已有应用见 [PhaseEncoding](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/lean/OAI/Analysis/PlaneSpectrum/PhaseEncoding.lean)、[Powers385](https://github.com/JonahGao786/erdos-385-lean/blob/096050b24c6b0ed50f252cbc0f798e52fc46dd84/work/Atg385/Powers385/Newton.lean)、[Rhone](https://github.com/cenozoic-works/rhone-theory/blob/65eb9e0a2c9b56595d583f4b5403e9b354726ebd/Rhone/Statistics/SamplingFormulas/GeneDiversitySpectrum.lean)。

[7 条定理](NewtonPoly18.tsv) · [公理审计](NewtonPoly18Audit.lean)。运行 `lake build NewtonPoly18` 和 `lake env lean NewtonPoly18Audit.lean`。

## 用有限个矩阵符号差计数

[子族中全部获胜指标的个数](Run18HermiteAlgResult.lean)等于有限个带权矩阵符号差的线性组合。通过幺半群代数展开多项式符号的乘积，并合并相同的多项式。公式覆盖空族、并列和导数为零的情形。本步输入仍含全局与子族的候选多项式。

[9 条定理](HermiteAlg18.tsv) · [公理审计](HermiteAlg18Audit.lean)。运行 `lake build HermiteAlg18` 和 `lake env lean HermiteAlg18Audit.lean`。

## 实候选族的 Hermite 符号差公式

对任意实权函数，矩阵阶数达到不同候选值的个数时，[正负惯性指数之差等于权重符号对不同取值的和](Run18HermiteIdxResult.lean)。求值给出正定子空间维数的上界，在非正节点补零再插值可以达到上界。这是经典方法的独立特化证明，相关实现见 [CatLib](https://github.com/shencebebetterme/CatLib/blob/6ed4e73d58df27602e4f37461a0773b7691d8584/CatLib/LinearAlgebra/PowerMoments.lean)、[MathFinLib](https://github.com/formal-applied-math/mathfinlib/blob/d3e38c603e10d079c1f6f53d51f34116cf25231a/MathFinLib/Probability/Analysis/RealRoots/HermiteIdentity.lean)、[Azurite](https://github.com/mhogrefe/azurite/blob/ba53eeef03a7578bf059477320ea4f7ce7e978bb/Azurite/Texts/BasuPollackRoy/Chapter4/Section4_3/Theorem_4_58.lean)。此处尚未证明数值消元算法。

[10 条定理](HermiteIdx18.tsv) · [公理审计](HermiteIdx18Audit.lean)。运行 `lake build HermiteIdx18` 和 `lake env lean HermiteIdx18Audit.lean`。

## 不同取值上的矩矩阵

[带权汉克尔矩阵的二次型](Run18HermiteMomResult.lean)分解为平方项之和，各项系数等于权重乘重数。矩阵阶数达到不同候选值的个数时，插值给出求值映射的右逆。这些是经典方法，相关 Lean 实现见 [CatLib](https://github.com/shencebebetterme/CatLib/blob/6ed4e73d58df27602e4f37461a0773b7691d8584/CatLib/LinearAlgebra/PowerMoments.lean)、[MathFinLib](https://github.com/formal-applied-math/mathfinlib/blob/d3e38c603e10d079c1f6f53d51f34116cf25231a/MathFinLib/Probability/Analysis/RealRoots/HermiteIdentity.lean)、[Azurite](https://github.com/mhogrefe/azurite/blob/ba53eeef03a7578bf059477320ea4f7ce7e978bb/Azurite/Texts/BasuPollackRoy/Chapter4/Section4_3/Theorem_4_58.lean)。

[8 条定理](HermiteMom18.tsv) · [公理审计](HermiteMom18Audit.lean)。运行 `lake build HermiteMom18` 和 `lake env lean HermiteMom18Audit.lean`。

## 符号公式计数高斯极值分布的获胜角度

在 $n\ge1$、$\alpha>1$、$0\le h\le\log n$ 下，对每个合法重数模式，[两个符号表达式相乘求和](Run18SignRowsResult.lean)得到该模式的获胜角度数。这个数为正当且仅当有该模式的最优分布。极大、极小均成立，结果与示性函数积分一致。本步仍在各个不同的候选值处求值，化为矩阵计算需要另证。

[8 条定理](SignRows18.tsv) · [公理审计](SignRows18Audit.lean)。运行 `lake build SignRows18` 和 `lake env lean SignRows18Audit.lean`。

## 子族内的全局并列计数

对有限候选族和任意指标子集，在子集的各个不同取值处，[把全局最大值判别式乘以子集的重数表达式再求和](Run18SignTiesResult.lean)，得到子集中达到全局最大值的指标个数。空子集也适用。

[2 条定理](SignTies18.tsv) · [公理审计](SignTies18Audit.lean)。运行 `lake build SignTies18` 和 `lake env lean SignTies18Audit.lean`。

## 用导数符号恢复重数

在候选值处，[各阶导数为零的判别因子依次相乘后求和](Run18SignMultResult.lean)，得到该值在候选族中的出现次数。首个非零导数的阶数就是重数。证明覆盖所有候选值相等的情况。

[6 条定理](SignMult18.tsv) · [公理审计](SignMult18Audit.lean)。运行 `lake build SignMult18` 和 `lake env lean SignMult18Audit.lean`。

## 用导数符号判定最大候选值

对每个候选值，[符号因子的乘积](Run18SignIndicatorResult.lean)在该值最大时等于一，其余情况等于零。并列最大值全部保留。普通导数与泰勒系数之间的阶乘关系是标准结论，[LeanCanny](https://github.com/edemaine/lean-canny/blob/970f28a5ecefc1327402ade16c068aa4b1b2c183/LeanCanny/Algebra/PolynomialLocalSign.lean)、[Hex](https://github.com/kim-em/hex-dev/blob/692c9889ecc496da52cdeedc5632a2b9b8463e84/HexRealClosureTheory/LocalSigns.lean)、[NumericalCertificates](https://github.com/lemma-farm/numerical-certificates/blob/b4c28aa0b3b4db894a941c60f2185e21670f77a1/NumericalCertificates/Auxiliary.lean) 中已有相关实现。本证明直接使用 mathlib。

[5 条定理](SignIndicator18.tsv) · [公理审计](SignIndicator18Audit.lean)。运行 `lake build SignIndicator18` 和 `lake env lean SignIndicator18Audit.lean`。

## 用泰勒系数判定最大候选值

对含重复值的 $M$ 个实数，构造 $P(X)=\prod_i(X-f_i)$。在候选值 $z$ 处，[$P(X+z)$ 的第 $1$ 到第 $M$ 次系数全部非负，当且仅当 $z$ 是最大候选值](Run18SignTaylorResult.lean)。这是定理 24 符号判据中的初等多项式步骤。

[7 条定理](SignTaylor18.tsv) · [公理审计](SignTaylor18Audit.lean)。运行 `lake build SignTaylor18` 和 `lake env lean SignTaylor18Audit.lean`。

## 每个最优置换类恰有一个获胜角度

固定合法重数行和可行熵后，[该模式的每个最优分布在忽略坐标置换时对应唯一的获胜角度](Run18RootClassResult.lean)。反过来，该角度生成的所有标号分布都达到极值且具有指定重数。行积分由此计数最优分布的置换类。

[5 条定理](RootClass18.tsv) · [公理审计](RootClass18Audit.lean)。运行 `lake build RootClass18` 和 `lake env lean RootClass18Audit.lean`。

## 统一计算带符号幂和与获胜角度数

每个允许行均有[所有带符号幂和及指示函数计数的积分公式](Run18RootMomentPower.lean)。将 `orbit11Answer` 给出的最优值代入，[一个指示函数积分恰好给出全局获胜的角度个数](Run18RootMomentResult.lean)。不同角度即使取值相同也分别计数。公式需要在积分内使用精确判据。

[5 条定理](RootMoment18.tsv) · [公理审计](RootMoment18Audit.lean)。运行 `lake build RootMoment18` 和 `lake env lean RootMoment18Audit.lean`。

## 任意实权重的零点求和公式

对在 $(0,1)$ 上连续且只有有限个零点的 $F$，用 $g$ 在每个分支右端点处的值加权。[扣除最右端点贡献后的积分](Run18RootTraceResult.lean)恰为 $g$ 在所有不同零点上的和。证明覆盖任意实值 $g$ 的被积函数可积性。取指示函数即可统计满足给定条件的零点数。

[3 条定理](RootTrace18.tsv) · [公理审计](RootTrace18Audit.lean)。运行 `lake build RootTrace18` 和 `lake env lean RootTrace18Audit.lean`。

## 逐个零点的权重

用[长度判据](Run18RootNextHit.lean)恢复右方第一个零点，若已无零点则返回 $1$。用任意函数 $g$ 在该位置的取值加权区间长度的倒数，便可[提取剩余最小零点 $c$ 处的 $g(c)$](Run18RootNextResult.lean)。最后的无根区间贡献 $g(1)$。

[6 条定理](RootNext18.tsv) · [公理审计](RootNext18Audit.lean)。运行 `lake build RootNext18` 和 `lake env lean RootNext18Audit.lean`。

## 任意有限维的直接积分分类

对 $n\ge1$、$\alpha>1$、$0\le h\le\log n$，[直接公式生成的有限集](Run18RootFullResult.lean)等于全部带标号极大值或极小值分布。定义只用有界重数循环、积分计数、按序号取角度、径向积分、弱比较和置换，无需角度求根。需要精确嵌套积分与精确比较。这是定理 24 直接分类的另一种构造。原文指定的对数导数公式与定理 20 的数值上界仍待核验。

[4 条定理](RootFull18.tsv) · [公理审计](RootFull18Audit.lean)。运行 `lake build RootFull18` 和 `lake env lean RootFull18Audit.lean`。

## 直接角度公式和充分提取层数

每个合法三值行的积分计数[等于驻点根数，并给出最早完整层的上界](Run18RootDirectCount.lean)。径向尺度也用积分表示时，[按序号提取的角度表与此前的递归输出相等](Run18RootDirectResult.lean)。这一层数界依赖重数、阶数和熵，使用精确实数比较和嵌套积分。

[8 条定理](RootDirect18.tsv) · [公理审计](RootDirect18Audit.lean)。运行 `lake build RootDirect18` 和 `lake env lean RootDirect18Audit.lean`。

## 由前缀计数恢复每个根

记 $N(t)$ 为开区间 $(0,t)$ 的积分根数。对 $j=0,\ldots,N(1)-1$，集合 $\{t\in(0,1):N(t)\le j\}$ 的长度[等于前面恰有 $j$ 个根的零点](Run18RootRankAt.lean)。[所得有限集](Run18RootRankResult.lean)恰为全部零点。只需函数在开区间内连续且零点集有限。

[6 条定理](RootRank18.tsv) · [公理审计](RootRank18Audit.lean)。运行 `lake build RootRank18` 和 `lake env lean RootRank18Audit.lean`。

## 不使用导数的区间零点计数

设 $0\le a<b\le1$，$F$ 在 $(0,1)$ 上连续，且在 $(a,b)$ 中只有有限个零点。对于非零点 $x$，令 $L(x)$ 为其所在无根分支在 $(a,b)$ 内的长度。[不同内零点的总数](Run18RootIntegralResult.lean)等于 $\int_a^b L(x)^{-1}\,dx-1$。证明包含可积性和每个分支恰贡献一次。$L$ 的构造本身需要嵌套精确积分。相关工作包括 [Hungerbühler 和 Wasem](https://arxiv.org/abs/1808.09690) 使用导数的积分公式。此处不主张首创积分计数方法。

[3 条定理](RootIntegral18.tsv) · [公理审计](RootIntegral18Audit.lean)。运行 `lake build RootIntegral18` 和 `lake env lean RootIntegral18Audit.lean`。

## 无根区间长度倒数的积分

对 $F$ 非零的内点，用[开区间精确判据](Run18RootMassCell.lean)测量不跨越零点即可到达的区间长度。该长度的倒数[在每个内部无零点的区间上积分为一，且可在零点处分段相加](Run18RootMassResult.lean)。切分点的取值不影响积分等式。

[8 条定理](RootMass18.tsv) · [公理审计](RootMass18Audit.lean)。运行 `lake build RootMass18` 和 `lake env lean RootMass18Audit.lean`。

## 全部带标号极值分布的精确有限筛选

当 $n\ge1$、$\alpha>1$ 且 $0\le h\le\log n$ 时，[有限集恰好给出所有极大值或极小值分布](Run18RootSelectResult.lean)。在有限驻点表上比较标量值，保留全部并列项，再对置换取并集。公式使用精确实数运算、定积分和相邻计数首次相等的判据。初等闭式和指定的统一根数上界仍未得到。

[5 条定理](RootSelect18.tsv) · [公理审计](RootSelect18Audit.lean)。运行 `lake build RootSelect18` 和 `lake env lean RootSelect18Audit.lean`。

## 任意有限维的驻点候选表

[有限重数循环](Run18RootTableIndex.lean)对每个允许的三值模式使用最早完整角度列表，生成且仅生成所有允许索引。索引对应的[有限分布表](Run18RootTableResult.lean)与原排序候选集相等，适用于任意 $\alpha>1$ 的极大值和极小值问题。

[5 条定理](RootTable18.tsv) · [公理审计](RootTable18Audit.lean)。运行 `lake build RootTable18` 和 `lake env lean RootTable18Audit.lean`。

## 每个允许三值模式的最早完整层数

相邻两层精确计数相等时停止。[首次相等时的前一层是最早完整层](Run18RootListTriple.lean)，不超过实际驻点根数。[有限行判据](Run18RootListResult.lean)与原候选索引条件等价，包含均匀分布、二值分布和无根行。判据需要精确比较与积分。

[6 条定理](RootList18.tsv) · [公理审计](RootList18Audit.lean)。运行 `lake build RootList18` 和 `lake env lean RootList18Audit.lean`。

## 有限零点集的首次与永久停止层数

定义 $D$ 为相邻层计数首次相等时的前一层。若零点集有限且有 $r$ 个元素，[第 $j$ 层完整当且仅当 $j\ge D$](Run18RootDepthResult.lean)，且 $D\le r$。定义使用精确判据，无需预先输入根数。

[4 条定理](RootDepth18.tsv) · [公理审计](RootDepth18Audit.lean)。运行 `lake build RootDepth18` 和 `lake env lean RootDepth18Audit.lean`。

## 相邻层计数相等的精确停止判据

对开单位区间上的连续实函数，[第 $j$ 和 $j+1$ 层根数相等，当且仅当第 $j$ 层已提取给定开子区间内的全部零点](Run18RootStopResult.lean)。若有遗漏，下一层必会新增至少一个根。判据依赖 `orbit11Hits` 的精确积分测试，涵盖不变号的根。

[3 条定理](RootStop18.tsv) · [公理审计](RootStop18Audit.lean)。运行 `lake build RootStop18` 和 `lake env lean RootStop18Audit.lean`。

## 候选表全部驻点根的有限性

对任意 $\alpha>1$ 和任意熵，[每个允许的重数模式都只有有限个驻点根](Run18RootFinResult.lean)，包括没有达到极值的驻点。[单点组结论](Run18RootFinOne.lean)允许单点组处于三个位置中的任意一个。定理 20 的定性有限性由此得到。根数的指定上界与参数胞腔分解仍待形式化。

[4 条定理](RootFin18.tsv) · [公理审计](RootFin18Audit.lean)。运行 `lake build RootFin18` 和 `lake env lean RootFin18Audit.lean`。

## 高熵区间的全部驻点根有限性

当 $l,m>0$、$\alpha>1$ 且 $h>\log(l+m)$ 时，$(1,l,m)$ 行的[全部驻点根有限](Run18RootHighResult.lean)。若根无穷，中点和两种端点必须等宽。满支撑与最小值两值定理说明这个共同值是全局最小值，和三值中点的严格不等式矛盾。证明调用了已核验的最小值定理及其数值证书。

[3 条定理](RootHigh18.tsv) · [公理审计](RootHigh18Audit.lean)。运行 `lake build RootHigh18` 和 `lake env lean RootHigh18Audit.lean`。

## 两个单点端点的宽度比较

合并后的两种重数分别为 $(k+l,m)$ 和 $(k,l+m)$。若 $(1,l,m)$ 行的驻点根无穷，依次变换单点组的位置可得[单大值分布、单小值分布与三值中点等宽](Run18RootEndsResult.lean)。

[5 条定理](RootEnds18.tsv) · [公理审计](RootEnds18Audit.lean)。运行 `lake build RootEnds18` 和 `lake env lean RootEnds18Audit.lean`。

## 若驻点根无穷则宽度恒定

若某行驻点根无穷，则每个内点都是驻点。[从左端到右端均能取到中点的宽度](Run18RootConstResult.lean)，且两个端点的熵方程都有正尺度解。证明结合了开区间的零导数与端点处的半径解析延拓。

[4 条定理](RootConst18.tsv) · [公理审计](RootConst18Audit.lean)。运行 `lake build RootConst18` 和 `lake env lean RootConst18Audit.lean`。

## 三组驻点处的宽度导数

三组均非空时，每个驻点根处的[归一化宽度导数为零](Run18RootPathResult.lean)。熵方程的正尺度解可在两个合并端点处解析延拓，在开区间内局部等于归一化半径。

[5 条定理](RootPath18.tsv) · [公理审计](RootPath18Audit.lean)。运行 `lake build RootPath18` 和 `lake env lean RootPath18Audit.lean`。

## 最大合并熵以下所有排列的驻点根有限性

设 $r=k+l+m$，$\alpha>1$，三组重数均正。若 $h\le\log(r-\min(k,l,m))$，[全部驻点根有限](Run18RootRowsResult.lean)。根集无穷会传递给全部六种排列。对包含单点组的论文模式，仅剩 $\log(r-1)<h<\log r$ 需要排查。本结论未给出根数的数值上界。

[6 条定理](RootRows18.tsv) · [公理审计](RootRows18Audit.lean)。运行 `lake build RootRows18` 和 `lake env lean RootRows18Audit.lean`。

## 两个合并端点外的重排公式

单位区间外的解可换成正尺度且间隙比在单位区间内的解。[左端换位](Run18RootFlipLeft.lean)将 $u<0$ 变为 $-u/(1-u)$ 并交换前两组重数。[右端换位](Run18RootFlipRight.lean)将 $u>1$ 变为 $1/u$ 并交换后两组重数。两种变换都保持熵方程和驻点方程。

[6 条定理](RootFlip18.tsv) · [公理审计](RootFlip18Audit.lean)。运行 `lake build RootFlip18` 和 `lake env lean RootFlip18Audit.lean`。

## 首次合并熵以下的驻点根有限性

任取 $\alpha>1$ 和正重数 $(k,l,m)$。若 $h\le\log(k+l)$，则[全部驻点根组成有限集](Run18RootLowResult.lean)，包括没有取得极值的根。若根有无穷多个，延拓到间隙比零时前两组合并，熵必须严格大于这个上界。尚未给出根数的数值上界。

[3 条定理](RootLow18.tsv) · [公理审计](RootLow18Audit.lean)。运行 `lake build RootLow18` 和 `lake env lean RootLow18Audit.lean`。

## 驻点根无穷时的解析延拓

固定正重数且 $\alpha>1$。若驻点间隙比有无限多个，则[闭单位区间的每一点](Run18RootArcResult.lean)都有一个开邻域，其中每个间隙比都对应一个同时满足幂和方程与驻点方程的正尺度。证明包含紧性与解析正则性，未假定最优性。

[6 条定理](RootArc18.tsv) · [公理审计](RootArc18Audit.lean)。运行 `lake build RootArc18` 和 `lake env lean RootArc18Audit.lean`。

## 全部三值驻点根的尺度与重数上界

设 $\alpha>1$ 且三种重数 $(k,l,m)$ 均为正。[每个驻点根](Run18RootBoxResult.lean)的半径至多为 $2U_{\alpha-1}$，总支撑数至多为 $N(U_{\alpha-1})$，且 $k+l\le N(R_{\alpha-1})$。割线斜率相等使上界在比较目标值之前就成立。这一步控制根所在的范围，根数需另证。

[3 条定理](RootBox18.tsv) · [公理审计](RootBox18Audit.lean)。运行 `lake build RootBox18` 和 `lake env lean RootBox18Audit.lean`。

## 随阶数变化的统一误差界

存在[同一个整数截断](Run18WideRangeResult.lean) $d(u)$，在 $u\downarrow0$ 时单调趋于无穷。对充分小的 $u$，[支撑表](Run18WideRangeTable.lean)在 $2\le N\le d(u)+4$ 内给出全部转换。在任意更高维，表中可判定至 $d(u)+3$ 的所有支撑数及与下一支撑数的并列。对 $2\le j\le d(u)+2$，[逐行估计](Run18WideRangeRow.lean)给出对数位移扣除公共首项后的误差小于 $R/(d(u)+1)$，归一化质量和原始熵的对数间距相对误差也小于该界，其中 $R=u\log^2(1/u)$。构造要检验整个阶数区间，尚无 $d(u)$ 的有效增长下界，未达到定理 40 指定的指数范围。

[10 条定理](WideRange18.tsv) · [公理审计](WideRange18Audit.lean)。运行 `lake build WideRange18` 和 `lake env lean WideRange18Audit.lean`。

## 原始熵对数间距的首项抵消

设 $R=u\log^2(1/u)$，$H_j$ 为支撑数 $j$ 与 $j+1$ 并列的熵值。固定 $j\ge2$ 时，[相邻对数间距](Run18WideSpacingAdjacent.lean)满足 $\log(H_{j+1}/H_j)=\tfrac12\log((j+1)/(j-1))+o(R)$。固定四维以上的极大值形状转换熵 $S$，[跨极值的比值](Run18WideSpacingMixed.lean)满足 $\log(S/H_j)=\log(m_S/m_j)+o(R)$，其中两个质量是相应极限转换值。两者的正首项修正相互抵消。

[6 条定理](WideSpacing18.tsv) · [公理审计](WideSpacing18Audit.lean)。运行 `lake build WideSpacing18` 和 `lake env lean WideSpacing18Audit.lean`。

## 从归一化质量回到原始熵

设 $R=u\log^2(1/u)$，$L=1-\exp(-\zeta)$。若 $M\to m>0$ 且 $(M-m)/(mR)\to a$，则[原始熵](Run18WideLogResult.lean)满足 $\log h=\log(mL)-K(u)-\log u+aR+o(R)$。换元使用 $x>0$ 时的误差界 $0\le\log x-\log(1-e^{-x})\le x$。

[6 条定理](WideLog18.tsv) · [公理审计](WideLog18Audit.lean)。运行 `lake build WideLog18` 和 `lake env lean WideLog18Audit.lean`。

## 严格下降时的支撑数与归一化熵下界

令 $u\downarrow0$，允许环境维数和两个正熵 $x<y$ 一起变化。只要选出的最优支撑数一直满足 $j(x)>k(y)$，则[较小的支撑数 $k(y)$ 和较早的归一化熵 $M(u,x)$ 均趋于无穷](Run18WideEscapeResult.lean)。并列时可任意选取。这里尚无有效增长速度。

[5 条定理](WideEscape18.tsv) · [公理审计](WideEscape18Audit.lean)。运行 `lake build WideEscape18` 和 `lake env lean WideEscape18Audit.lean`。

## 覆盖所有环境维数及恰好满支撑的边界

固定 $k\ge2$，取充分小的 $u>0$，可对任意正熵与任意维数 $N$ 判定支撑数 $k$ 是否最优。若 $N<k$ 则不可行。否则左端点为 $k-1$ 和 $k$ 的并列熵值，[二点情形](Run18WideRankBinary.lean)从零的右侧开始。若 $N>k$，[右端点](Run18WideRankResult.lean)为 $k$ 和 $k+1$ 的并列熵值，若 $N=k$ 则为 $\log k$。所有正端点均包含在内。

[5 条定理](WideRank18.tsv) · [公理审计](WideRank18Audit.lean)。运行 `lake build WideRank18` 和 `lake env lean WideRank18Audit.lean`。

## 固定支撑数的闭熵区间

记 $H_j$ 为支撑数 $j$ 与 $j+1$ 的并列熵值。固定 $k\ge3$，取充分小的 $u>0$。在每个 $N\ge k+1$ 中，[支撑数 $k$ 最优的范围](Run18WideBandResult.lean)恰为 $[H_{k-1},H_k]$，在[区间内部](Run18WideBandInterior.lean)只有这一种支撑数最优。两个端点都保留并列。

[4 条定理](WideBand18.tsv) · [公理审计](WideBand18Audit.lean)。运行 `lake build WideBand18` 和 `lake env lean WideBand18Audit.lean`。

## 固定支撑上限下的全正熵分类

固定 $k\ge2$。对充分小的 $u>0$ 和每个 $N\ge k+1$，[存在支撑不超过 $k$ 的最优分布](Run18WideWindowResult.lean)当且仅当正熵不超过 $k$ 和 $k+1$ 的并列阈值。在此范围内，前 $k-1$ 个阈值给出全部极小分布。在所有正熵上，这张表给出不超过 $k$ 的全部最优支撑数，超过该阈值后对应集合为空。

[4 条定理](WideWindow18.tsv) · [公理审计](WideWindow18Audit.lean)。运行 `lake build WideWindow18` 和 `lake env lean WideWindow18Audit.lean`。

## 相邻支撑并列的熵值与环境维数无关

固定整数 $k\ge2$。对充分小的 $u>0$，[支撑数 $k$ 和 $k+1$ 同时最优](Run18WideEventResult.lean)的正熵值恰有一个，对所有 $N\ge k+1$ 相同。此处恰好两个置换轨道取到最小值，带标号解数共为 $N\binom{N}{k}$。阶数门槛仍可依赖 $k$。

[1 条定理](WideEvent18.tsv) · [公理审计](WideEvent18Audit.lean)。运行 `lake build WideEvent18` 和 `lake env lean WideEvent18Audit.lean`。

## 所有有限维共用的初始支撑表

任意固定整数 $r\ge0$。当 $u=\alpha-1>0$ 充分小时，[同一规则](Run18WideAllResult.lean)覆盖所有 $N\ge2$ 及满足 $M(u,h)\le e\sqrt{(r+1)(r+2)}$ 的全部正熵。取前 $\min(N-2,r)$ 个阈值，分别统计严格小于及小于等于 $h$ 的个数，各加二得到所有最优支撑数，非并列时两数相同。[表中](Run18TinyTableClass.lean)也给出最优分布与带标号的精确解数。阶数门槛可以依赖 $r$，无需限制 $N$ 或给定熵的正下界。

[5 条定理](WideAll18.tsv) · [公理审计](WideAll18Audit.lean)。运行 `lake build WideAll18` 和 `lake env lean WideAll18Audit.lean`。

## 在所有有限维排除大支撑

固定 $M$ 所在的正半轴紧子集。当 $u>0$ 充分小时，任意有限维的[每个极小分布](Run18WideExcludeResult.lean)去掉一个最大坐标后，正坐标数严格小于 $\exp(0.49 K(u))$。[同一超滤子](Run18WideExcludePath.lean)使熵与宽度的极限估计适用于同一条路径。应用全正支撑估计前先删除零坐标。

[4 条定理](WideExclude18.tsv) · [公理审计](WideExclude18Audit.lean)。运行 `lake build WideExclude18` 和 `lake env lean WideExclude18Audit.lean`。

## 大支撑极小分布的必要不等式

设全正支撑的极小分布满足 $M\to m>0$，去掉最大坐标后的归一化质量趋于 $s>0$，截断支撑尺度趋于 $w$。与[二点分布比较](Run18WideLowerResult.lean)给出 $\sqrt{2}\,s(1+w)\le 2m$。

[3 条定理](WideLower18.tsv) · [公理审计](WideLower18Audit.lean)。运行 `lake build WideLower18` 和 `lake env lean WideLower18Audit.lean`。

## 熵约束给出的尾部质量下界

设去掉一个指定坐标后的质量除以 $\rho$ 趋于 $s$，截断后的支撑尺度趋于 $w$。若 $M\to m$，则[熵亏损估计](Run18WideMassResult.lean)给出 $mL\le s A(w)$。在截断端点只用到 $mL\le s$。

[4 条定理](WideMass18.tsv) · [公理审计](WideMass18Audit.lean)。运行 `lake build WideMass18` 和 `lake env lean WideMass18Audit.lean`。

## 支撑规模的极限

对 $d$ 个跟随者，将 $\sqrt{\log d/K}$ [截断](Run18WideIndexBase.lean)于 $11/10$。若所得极限 $w<11/10$，则[推出](Run18WideIndexLimit.lean) $u\log d\to\zeta w^2$。另有[小尾部极限](Run18WideIndexRare.lean)，适用于尾部质量除以 $\rho$ 趋于正常数的情形。

[4 条定理](WideIndex18.tsv) · [公理审计](WideIndex18Audit.lean)。运行 `lake build WideIndex18` 和 `lake env lean WideIndex18Audit.lean`。

## 不限制环境维数的宽度首项上界

若 $u\downarrow0$ 时 $M(u,h)\to m>0$，则最小宽度除以 $\rho(u)\sqrt{K(u)}$ 后，在全部有限维中都有[同一个趋于 $2m$ 的上界](Run18WideUpperResult.lean)。该单侧估计来自二点竞争分布。

[3 条定理](WideUpper18.tsv) · [公理审计](WideUpper18Audit.lean)。运行 `lake build WideUpper18` 和 `lake env lean WideUpper18Audit.lean`。

## 大支撑比较中的严格标量不等式

令 $L=1-e^{-\zeta}$，其中 $\zeta>1$ 且 $e^\zeta=1+2\zeta$。在 $0.7\le w<1.1$ 上取 $A(w)=1-e^{-\zeta(1+w^2)}$，端点另取 $A(1.1)=1$。已用[纯解析证明](Run18WideScalarResult.lean)验证

$$ 2A(w)<L\sqrt{2}(1+w)\qquad (0.7\le w\le1.1). $$

证明使用[切线估计](Run18WideScalarLine.lean)与有理数界。这是比较大支撑和二点竞争分布的标量步骤。

[6 条定理](WideScalar18.tsv) · [公理审计](WideScalar18Audit.lean)。运行 `lake build WideScalar18` 和 `lake env lean WideScalar18Audit.lean`。

## 整个起始区间上的精确分类

固定 $0<T<\zeta$ 和任意整数 $r\ge0$。对充分小的 $u>0$，[有限表定理](Run18ThinWholeResult.lean)同时适用于

$$ 2\le N\le1+e^{T/(2u)},\qquad h>0,\qquad M(u,h)\le e\sqrt{(r+1)(r+2)}. $$

最优支撑数均至多为 $r+2$，前 $\min(N-2,r)$ 个统一转折点足以刻画和计数全部最小值分布。覆盖任意小正熵及上端点。这里 $r$ 固定，定理 40 中质量上界随阶数增长的部分仍待证明。

[2 条定理](ThinWhole18.tsv) · [公理审计](ThinWhole18Audit.lean)。运行 `lake build ThinWhole18` 和 `lake env lean ThinWhole18Audit.lean`。

## 首个极限转折点以内的全部正熵

固定 $0<T<\zeta$，其中 $e^\zeta=1+2\zeta$ 且 $\zeta>1$。对充分小的 $u>0$、每个 $2\le N\le1+\exp(T/(2u))$ 和所有满足 $M(u,h)\le e\sqrt2$ 的 $h>0$，[唯一的最优分布类型](Run18ThinBandResult.lean)是二点分布。无需正质量下截断。[上端点](Run18ThinBandBase.lean)使用转折点的严格偏移方向，向左延伸使用同一二点分布在较小阶数下的最优性。

[6 条定理](ThinBand18.tsv) · [公理审计](ThinBand18Audit.lean)。运行 `lake build ThinBand18` 和 `lake env lean ThinBand18Audit.lean`。

## 显式支撑间隙与指数系数小于二分之一的完整分类

固定 $a<1/2$ 与整数 $r\ge0$，中心质量在满足 $M\le e\sqrt{(r+1)(r+2)}$ 的正紧集上变动。充分小的阶数增量下，[支撑间隙定理](Run18ThinTableGap.lean)适用于任意 $N\ge2$。每个最小值分布要么支撑数至多为 $r+2$，要么正尾部坐标数多于 $e^{aK(u)}$。

若 $N-1\le e^{aK(u)}$，[有限表](Run18ThinTableResult.lean)至多使用 $\min(N-2,r)$ 个转折点，给出最小值降维、支撑数、最优分布及带标签解数。阶数门槛可依赖紧集、$a$ 和 $r$。

[4 条定理](ThinTable18.tsv) · [公理审计](ThinTable18Audit.lean)。运行 `lake build ThinTable18` 和 `lake env lean ThinTable18Audit.lean`。

## 任意环境维数中的支撑间隙

把中心质量限制在正半轴上一个固定紧集内，固定 $a<1/2$。充分小的阶数增量下，不论可用坐标有多少，正尾部坐标数不超过 $\exp(aK(u))$ 的每个最小值分布都满足[同一个整数上界](Run18ThinBoundCompact.lean)。因此超过这一上界的最优支撑必有多于 $\exp(aK(u))$ 个正尾部坐标。这里没有断言这类大支撑一定存在。

[3 条定理](ThinBound18.tsv) · [公理审计](ThinBound18Audit.lean)。运行 `lake build ThinBound18` 和 `lake env lean ThinBound18Audit.lean`。

## 任意维数中最小值分布的加强近似

沿任意滤子令 $u\downarrow0$、$M\to m\in(0,\infty)$，固定 $a<1/2$。当正尾部坐标数不超过 $e^{aK(u)}$ 时，对每个固定非负整数 $q$，[归一化最小宽度与单坐标代价之和的差](Run18ThinTailResult.lean)一致为 $o(K^{-q})$。这里用到[精确等质量性质](Run18ThinTailFlat.lean)，环境维数不限。

[3 条定理](ThinTail18.tsv) · [公理审计](ThinTail18Audit.lean)。运行 `lake build ThinTail18` 和 `lake env lean ThinTail18Audit.lean`。

## 分散尾部的重叠误差

固定 $a<1/2$ 和 $s\ge1$。除一个正参考坐标外，设其余正坐标共有 $1\le d\le e^{aK}$ 个，各自质量不超过 $s e^{-K}/d$。当 $K\to\infty$，对任意固定非负整数 $q$，[重叠误差](Run18ThinOverlapResult.lean)一致为 $o(e^{-K}K^{-q})$。环境维数不限，正尾部坐标的质量可以互不相等。

[3 条定理](ThinOverlap18.tsv) · [公理审计](ThinOverlap18Audit.lean)。运行 `lake build ThinOverlap18` 和 `lake env lean ThinOverlap18Audit.lean`。

## 指数范围内所有重数的统一高斯尾部阈值

固定 $a<1/2$、$s\ge1$、非负整数 $q$ 和 $\varepsilon>0$。对充分大的 $K$ 和所有实数 $1\le d\le e^{aK}$，存在[阈值](Run18ThinScaleResult.lean) $z\ge1$ 满足

$$ \Phi(-z)=2s e^{-K}/d,\qquad K^q d\,e^{-2z^2/3}<\varepsilon\Phi(-z). $$

[标量估计](Run18ThinScaleScale.lean)取三次方后使用因子 $K^{3q+2}\exp(-(1-2a)K)$。

[6 条定理](ThinScale18.tsv) · [公理审计](ThinScale18Audit.lean)。运行 `lake build ThinScale18` 和 `lake env lean ThinScale18Audit.lean`。

## 由单个尾部概率检验价格差

取一个正质量坐标 $j$，设其他正坐标共 $d$ 个，各自概率都不超过 $x$。给定 $z\ge1$，令 $E=\exp(-2z^2/3)$。若 $x+dE<\Phi(-z)$，则[参考坐标与每个正尾部坐标的价格差](Run18ThinPriceGap.lean)至少为 $\sqrt2z$，[二点宽度之和减去真实宽度](Run18ThinPriceResult.lean)落在 $[0,2d^2E]$ 中。证明选取价格最高的尾部坐标，对同时超过阈值的事件作积分估计。

[10 条定理](ThinPrice18.tsv) · [公理审计](ThinPrice18Audit.lean)。运行 `lake build ThinPrice18` 和 `lake env lean ThinPrice18Audit.lean`。

## 任意固定转折点的跨维存在唯一性

固定 $r\ge0$ 和 $a<1/6$。对依赖这两个参数的充分小阶数增量，在**每个**满足 $r+3\le N\le\exp(aK(u))$ 的维数中，[同一正熵](Run18TinyEventResult.lean)都是支撑数 $r+2,r+3$ 唯一的共存点。该熵下[两个最优轨道](Run18TinyEventTie.lean)合计恰有 $N\binom N{r+2}$ 个带标签的最小值分布。允许 $r$ 增长的共同阶数门槛仍待证明。

[3 条定理](TinyEvent18.tsv) · [公理审计](TinyEvent18Audit.lean)。运行 `lake build TinyEvent18` 和 `lake env lean TinyEvent18Audit.lean`。

## 极限转折点以内的显式支撑截断

固定 $a<1/6$ 和整数 $r\ge0$。在任意满足

$$ M\le e\sqrt{(r+1)(r+2)} $$

的正中心质量紧集上，对充分小的阶数增量及所有 $2\le N\le\exp(aK(u))$，每个最小值分布的支撑数都至多为 $r+2$。[精确分类和计数](Run18TinyCutResult.lean)至多使用 $\min(N-2,r)$ 个转折点。[严格正向偏移](Run18TinyCutRight.lean)保证包含极限质量等号情形。阶数增量范围仍是渐近的。

[3 条定理](TinyCut18.tsv) · [公理审计](TinyCut18Audit.lean)。运行 `lake build TinyCut18` 和 `lake env lean TinyCut18Audit.lean`。

## 一张有限表覆盖增长维数

固定 $a<1/6$ 并把中心质量限制在正半轴的紧子集上。对充分小的 $u>0$，[同一个有限截断](Run18TinyTableResult.lean) $d$ 适用于所有 $2\le N\le\exp(aK(u))$ 和范围内全部熵值。令 $l=\min(N-1,d)$，取前 $l-1$ 个统一转折熵 $H_i$，记

$$ k=1+\#\{i:H_i<h\},\qquad j=1+\#\{i:H_i\le h\}. $$

[所有最小值分布](Run18TinyTableClass.lean)都有一个最大坐标和 $k$ 或 $j$ 个相等的正尾部坐标。最小值与 $l+1$ 维相同。带标签的解数在 $j=k$ 时为 $N\binom{N-1}{k}$，否则为 $N\binom N j$。判定仍使用精确实数比较。

[3 条定理](TinyTable18.tsv) · [公理审计](TinyTable18Audit.lean)。运行 `lake build TinyTable18` 和 `lake env lean TinyTable18Audit.lean`。

## 扩维保留两个最小值轨道

设 $u>0$、$0<h<\log 2$，低维的最优分布为已知的一类或相邻两类。只要高维的所有最优支撑都能放入低维，[两个维数的最小值和最优支撑数集合就相同](Run18TinyLiftResult.lean)。相同的尾部重数也刻画更大标号集中的全部最优分布，包括并列时的两种情形。

[4 条定理](TinyLift18.tsv) · [公理审计](TinyLift18Audit.lean)。运行 `lake build TinyLift18` 和 `lake env lean TinyLift18Audit.lean`。

## 正质量紧集上的共同支撑上界

把中心质量限制在 $(0,\infty)$ 的任意固定紧子集内，固定 $a<1/6$。对充分小的 $u>0$，[同一个支撑上界](Run18TinyCompactResult.lean)同时覆盖该范围内所有熵值和所有 $N\le\exp(aK(u))$ 的维数。[紧性步骤](Run18TinyCompactUniform.lean)使用阶数增量与整数上的乘积滤子。

[2 条定理](TinyCompact18.tsv) · [公理审计](TinyCompact18Audit.lean)。运行 `lake build TinyCompact18` 和 `lake env lean TinyCompact18Audit.lean`。

## 最小值分布的维数无关支撑上界

沿任意滤子令 $u\downarrow0$，中心质量 $M\to m\in(0,\infty)$，固定 $a<1/6$。存在整数 $d$，使得最终所有 $2\le N\le\exp(aK(u))$ 中的[每个最小值分布](Run18TinyMinResult.lean)支撑数都不超过 $d+1$。

证明结合了[二点竞争分布](Run18TinyMinBound.lean)和[等质量正坐标的计数](Run18TinyMinCount.lean)。当前给出上界的存在性，定理 40 的完整熵和维数范围仍待证明。

[3 条定理](TinyMin18.tsv) · [公理审计](TinyMin18Audit.lean)。运行 `lake build TinyMin18` 和 `lake env lean TinyMin18Audit.lean`。

## 从归一化宽度上界检出第二个原子

设中心质量趋于有限的 $m>0$，固定 $a<1/6$ 并限制 $N\le\exp(aK(u))$。给定归一化宽度上界，对充分小的阶数增量，[满足上界的任意可行分布](Run18TinyWidthResult.lean)删去一个最大坐标后仍有一个坐标大于 $\delta\exp(-K(u))$，其中 $\delta>0$ 可统一选取。[尾部总质量下界](Run18TinyWidthFloor.lean)适用于任意维数和任意被删坐标。

[3 条定理](TinyWidth18.tsv) · [公理审计](TinyWidth18Audit.lean)。运行 `lake build TinyWidth18` 和 `lake env lean TinyWidth18Audit.lean`。

## 零质量附近的统一下界

给定任意实数 $A$，存在固定的 $\delta>0$，使充分小的 $u>0$ 和所有 $0\le y\le\delta$ 都满足[单坐标归一化代价](Run18TinyCostResult.lean)的不等式 $U_u(y)\ge Ay$。[中值定理证明](Run18TinyCostMean.lean)包括零端点。

[3 条定理](TinyCost18.tsv) · [公理审计](TinyCost18Audit.lean)。运行 `lake build TinyCost18` 和 `lake env lean TinyCost18Audit.lean`。

## 中心点以右整条半直线上的严格递增性

对充分小的 $u>0$，[中心化分位数差](Run18TinySlopeResult.lean)从 $K(u)$ 起处处具有严格正导数，包括中心点。证明使用[中心点的一阶修正](Run18TinySlopeCenter.lean)和指数加权分位数导数的单调性。

[6 条定理](TinySlope18.tsv) · [公理审计](TinySlope18Audit.lean)。运行 `lake build TinySlope18` 和 `lake env lean TinySlope18Audit.lean`。

## 任意维数中的有界最优支撑数集合

固定支撑上限 $D\ge2$。当阶数增量充分小时，[同一张严格递增的表](Run18RateWindowTable.lean)使用每对相邻支撑数在最小可用维数中的共存点。充分小的范围可依赖 $D$。

对任意 $N\ge D$ 及任意 $h>0$，[不超过 D 的全部最小值支撑数](Run18RateWindowResult.lean)要么为空，要么恰为

$$ \{2+\#\{i:H_i<h\},\;2+\#\{i:H_i\le h\}\}. $$

表中有 $D-2$ 项。定理允许更大的最优支撑数，也允许截断集合为空。

[5 条定理](RateWindow18.tsv) · [公理审计](RateWindow18Audit.lean)。运行 `lake build RateWindow18` 和 `lake env lean RateWindow18Audit.lean`。

## 保留同一个共存点的维数范围

固定相邻支撑数 $r+1,r+2$，$r\ge1$。当阶数增量充分小时，[范围定理](Run18RateRangeResult.lean)给出两种可能。要么所有 $N\ge r+2$ 都在同一熵值保留共存，要么恰好 $r+2\le N\le N_*$ 的维数保留共存。

若有最后一个维数 $N_*$，则每个更高维数在该熵值的全部最小分布都具有严格大于 $N_*$ 的支撑数。尚未确定哪一种可能发生。

[3 条定理](RateRange18.tsv) · [公理审计](RateRange18Audit.lean)。运行 `lake build RateRange18` 和 `lake env lean RateRange18Audit.lean`。

## 任意高维中相邻支撑数共存熵的唯一性

固定 $r\ge1$，阶数增量充分小的范围可依赖 $r$。在任意维数中，只要支撑数 $r+1,r+2$ 的最小分布在同一正熵值共存，该熵值就必定等于[维数 $r+2$ 下的共存熵](Run18RateUniversalUnique.lean)。首项相对位移系数为 $\kappa$。

在任意 $N\ge r+2$ 中，[共存的充要条件](Run18RateUniversalResult.lean)是在该熵值处最小值与维数 $r+2$ 时相同。定理允许维数增加后共存消失。

[4 条定理](RateUniversal18.tsv) · [公理审计](RateUniversal18Audit.lean)。运行 `lake build RateUniversal18` 和 `lake env lean RateUniversal18Audit.lean`。

## 最优支撑数集合在维数之间的传递

对任意阶数 $\alpha>1$ 和两维数下都可行的熵值，增加标签个数后有以下[二择一定理](Run18RateTransferResult.lean)。

* 最小值不变时，小维数的最优支撑数集合恰为大维数集合中不超过原维数的部分。
* 最小值严格下降时，每个新最小分布的支撑数都严格超过原维数。

若已知一个大维数的最优支撑数不超过原维数，[降维结论](Run18RateTransferDown.lean)无需预先假设原维数下的可行性。

[4 条定理](RateTransfer18.tsv) · [公理审计](RateTransfer18Audit.lean)。运行 `lake build RateTransfer18` 和 `lake env lean RateTransfer18Audit.lean`。

## 极大值形状转换点具有相同首项位移

固定 $N=c+2\ge4$。令 $m$ 为极限极大值转换质量，$s$ 为真实极大值形状转换熵。[位移定理](Run18RatePeakResult.lean)给出

$$ \frac{M(u,s)-m}{m\,u\log^2(1/u)}\longrightarrow \frac{e^\zeta}{2(2\zeta-1)^3}>0. $$

系数与[全部最小值支撑转换](Run18RateEventResult.lean)相同。转换点 $s$ 唯一。在 $0<h\le\log 2$ 上，等尾极大分布存在当且仅当 $h\le s$，分裂极大分布存在当且仅当 $h\ge s$。

证明先[合并双侧比较](Run18RatePeakLog.lean)，再还原位移。分裂族内唯一性与三维退化转换仍待证明。

[4 条定理](RatePeak18.tsv) · [公理审计](RatePeak18Audit.lean)。运行 `lake build RatePeak18` 和 `lake env lean RatePeak18Audit.lean`。

## 无需预选收敛极大分布的位移下界

假设常数向量最大化极限代价，其坐标小于一，并且每个充分小的参数都存在至少两个坐标不小于 $\rho$ 的极大分布。沿细化原滤子的任一超滤子，[单侧下界](Run18RateLargeResult.lean)成立。

[删除一个最大坐标](Run18RateLargeTwo.lean)后仍有一个足够大的尾坐标，排除了常数尾极限。允许极大分布与最大标签发生变化。

[4 条定理](RateLarge18.tsv) · [公理审计](RateLarge18Audit.lean)。运行 `lake build RateLarge18` 和 `lake env lean RateLarge18Audit.lean`。

## 极大分布路径给出的下界

令 $M\to m>0$，假设常数向量在总质量为 $m$ 的单纯形上使极限代价最大。若真实极大分布的尾向量按该质量归一化后收敛于非常数向量，[下界定理](Run18RateLowerResult.lean)给出趋零的 $d_u$，使得最终 $d_u\le L/R$。

证明将极大分布与可行等尾分布比较，并对每个当前向量使用[固定质量约束](Run18RateLowerShape.lean)。

[3 条定理](RateLower18.tsv) · [公理审计](RateLower18Audit.lean)。运行 `lake build RateLower18` 和 `lake env lean RateLower18Audit.lean`。

## 等尾极大值给出的单侧位移界

固定 $N=c+2\ge4$，令 $m$ 为极限问题的极大值转换质量，$M\to m$。沿任一存在等尾极大分布的路径，[上界定理](Run18RateUpperResult.lean)给出趋零的 $d_u$，使得最终 $L/R\le d_u$，其中 $L=\log(M/D)-\log m$。

证明利用[另一种极限最优向量](Run18RateUpperPartner.lean)构造满足真实熵约束的候选分布，无需假设 $M$ 的收敛速度。

[4 条定理](RateUpper18.tsv) · [公理审计](RateUpper18Audit.lean)。运行 `lake build RateUpper18` 和 `lake env lean RateUpper18Audit.lean`。

## 在指定熵下精确还原尾向量

对任意给定正质量的非负向量，[还原恒等式](Run18RateBackRecover.lean)在 $0<h<\log 2$ 时将它实现为可行分布的归一化尾向量。逐坐标等式包含单纯形边界。

当 $M\to m>0$ 时，[等尾分布](Run18RateBackResult.lean)精确实现常数向量。只要存在等尾极大分布，这个代表元的宽度就给出所有可行分布的上界。

[7 条定理](RateBack18.tsv) · [公理审计](RateBack18Audit.lean)。运行 `lake build RateBack18` 和 `lake env lean RateBack18Audit.lean`。

## 两个归一化尾向量的比较界

设 $M\to m>0$，两条路径缩放至质量 $m$ 后，尾向量分别趋于非常数向量和常数向量。[比较定理](Run18RateCompareResult.lean)构造共同误差 $d\to0$。若第一条路径的高斯宽度较大或相等，固定质量代价较小或相等，则 $d\le L/R$。两个不等式同时反向时有 $L/R\le d$。

两个蕴含均沿路径对充分小的 $u$ 逐点成立。比较使用当前真实宽度和当前缩放向量的代价。

[3 条定理](RateCompare18.tsv) · [公理审计](RateCompare18Audit.lean)。运行 `lake build RateCompare18` 和 `lake env lean RateCompare18Audit.lean`。

## 与常数尾向量比较时的非零系数

设两条路径的极限尾向量 $v,w$ 具有相同正质量，$w$ 为常数向量且 $v\ne w$。由[严格熵不等式](Run18RateSlopeVector.lean)得

$$ 2\Big(\sum_jP(w_j)-\sum_jP(v_j)\Big)>0. $$

这条经典不等式可由包含零点的[严格切线界](Run18RateSlopeTangent.lean)推出。[极限定理](Run18RateSlopeResult.lean)保证趋零的余项除以对应的变动系数后仍趋于零。

[5 条定理](RateSlope18.tsv) · [公理审计](RateSlope18Audit.lean)。运行 `lake build RateSlope18` 和 `lake env lean RateSlope18Audit.lean`。

## 固定总质量单纯形上的展开

令 $M\to m>0$，$T=mY/\sum Y$，$L=\log(M/D)-\log m$，$\widehat Z=mZ/(CM)$。固定有限维数，任意可行分布的[固定质量展开](Run18RateConeResult.lean)为

$$ \widehat Z=\sum_j F(T_j)-2L\sum_j P(T_j)+m L^2+o(R). $$

[精确恒等式](Run18RateConeIdentity.lean)保留了共同的二次项，无需预设 $M$ 趋于 $m$ 的速度。

[5 条定理](RateCone18.tsv) · [公理审计](RateCone18Audit.lean)。运行 `lake build RateCone18` 和 `lake env lean RateCone18Audit.lean`。

## 全部最小值支撑转换点的共同正相对位移

固定 $N=n+1\ge2$。对每个 $1\le r<n$，记 $h_r$ 为支撑数 $r+1$ 与 $r+2$ 的最小分布共存的[唯一熵值](Run18RateEventTable.lean)。令 $L_r=e\sqrt{r(r+1)}$。[同步位移定理](Run18RateEventResult.lean)加强了定理 29 对最小值转换点的阶估计。

$$ \frac{M(u,h_r)-L_r}{L_r\,u\log^2(1/u)}\longrightarrow\kappa=\frac{e^\zeta}{2(2\zeta-1)^3}>0. $$

每给定一个误差容限，同一充分小的 $u$ 区间适用于该维数下的全部转换点。每个转换点都向较大的 $M$ 移动。充分小的范围仍可依赖维数。

[5 条定理](RateEvent18.tsv) · [公理审计](RateEvent18Audit.lean)。运行 `lake build RateEvent18` 和 `lake env lean RateEvent18Audit.lean`。

## 正紧区间内任意两分支交点的首项位移

固定 $1\le r<s$，$L=e\sqrt{rs}$。当 $u\downarrow0$，若两支真实宽度相等且 $M$ 留在 $(0,\infty)$ 的紧子集内，[交点定理](Run18RateTieResult.lean)给出

$$ \frac{M-L}{u\log^2(1/u)}\longrightarrow\kappa L,\qquad \kappa=\frac{e^\zeta}{2(2\zeta-1)^3}>0. $$

证明无需假定 $M$ 收敛，先控制[对数误差](Run18RateTieLog.lean)，再[还原原始尺度](Run18RateTieTransfer.lean)。两支相等本身不能保证全局最优。

[6 条定理](RateTie18.tsv) · [公理审计](RateTie18Audit.lean)。运行 `lake build RateTie18` 和 `lake env lean RateTie18Audit.lean`。

## 任意两个等尾分支的宽度差

设 $Z_r$ 为一个最大坐标和 $r$ 个等值尾坐标所对应的实际中心化宽度。任取正整数 $r,s$，令 $L_{rs}=e\sqrt{rs}$，$A_{rs}=2C\log(s/r)$。若 $M\to m>0$，[宽度差公式](Run18RateCrossResult.lean)为

$$ Z_r-Z_s=A_{rs}M\big(\log(M/D)-\log L_{rs}\big)+o(R). $$

[单分支展开](Run18RateCrossValue.lean)保留真实熵约束。公式也适用于不相邻的支撑数。

[4 条定理](RateCross18.tsv) · [公理审计](RateCross18Audit.lean)。运行 `lake build RateCross18` 和 `lake env lean RateCross18Audit.lean`。

## 缩放后精确满足质量约束

固定有限维数且 $M\to m>0$。对任意可行分布删去一个最大坐标，将其余坐标除以 $\rho$ 得到 $Y$，令 $S=\sum_jY_j$，$V=Y/(SD/M)$。对充分小的 $u$，[向量 V 的总质量](Run18RateShapeMass.lean)精确等于 $M/D$，且[中心化高斯宽度](Run18RateShapeResult.lean)满足

$$ Z=CD\sum_j F(V_j)+o(R),\qquad R=u\log^2(1/u),\quad D=1+\kappa R. $$

[紧性](Run18RateShapeCompact.lean)与[收敛路径上的抵消](Run18RateShapePath.lean)使结论适用于支撑变化的情形，无需尾向量收敛或标签次序固定。

[8 条定理](RateShape18.tsv) · [公理审计](RateShape18Audit.lean)。运行 `lake build RateShape18` 和 `lake env lean RateShape18Audit.lean`。

## 所有尾坐标的共同缩放

写 $R=u\log^2(1/u)$，$D=1+\kappa R$。[缩放系数](Run18RateDilBase.lean)严格为正，满足

$$\kappa=\frac{a_*}{2C}=\frac{e^\zeta}{2(2\zeta-1)^3}.$$

固定有限维数，若 $Y_u\to v$ 且 $g_u=1+\kappa R+o(R)$，[缩放公式](Run18RateDilResult.lean)给出

$$\frac{CD\sum_j F(Y_{u,j}/g_u)-C\sum_j F(Y_{u,j})}{R}\longrightarrow a_*\sum_j P(v_j).$$

[单坐标证明](Run18RateDilScalar.lean)也适用于极限为零的坐标。

[9 条定理](RateDil18.tsv) · [公理审计](RateDil18Audit.lean)。运行 `lake build RateDil18` 和 `lake env lean RateDil18Audit.lean`。

## 熵坐标与真实尾质量的差

删除任一最大坐标，记真实归一化尾质量为 $S=(1-p_j)/\rho(u)$。固定有限维数且 $M(u,h)\to m>0$ 时，[质量定理](Run18RateMassResult.lean)给出

$$S-M(u,h)=o\big(u\log^2(1/u)\big).$$

[两条有限参数不等式](Run18RateMassBounds.lean)用尾部总质量控制每个非首位概率，允许零坐标。结论适用于任意可行分布和任意最大标签。

[5 条定理](RateMass18.tsv) · [公理审计](RateMass18Audit.lean)。运行 `lake build RateMass18` 和 `lake env lean RateMass18Audit.lean`。

## 真实高斯宽度的首项修正

固定有限维数，令 $u\downarrow0$ 且 $M(u,h)\to m>0$。删去一个最大坐标，其余坐标除以 $\rho(u)$。若所得向量 $Y_u$ 趋于 $v$，[中心化宽度展开](Run18RateWidthResult.lean)满足

$$\frac{Z_u-C\sum_j F(Y_{u,j})}{u\log^2(1/u)}\longrightarrow a_*\sum_j P(v_j).$$

定理适用于每条满足条件的可行分布路径，允许零坐标和标签次序变化。[真实宽度与单坐标代价之和的比较](Run18RateWidthDeviation.lean)控制了其余误差。

[4 条定理](RateWidth18.tsv) · [公理审计](RateWidth18Audit.lean)。运行 `lake build RateWidth18` 和 `lake env lean RateWidth18Audit.lean`。

## 标量代价修正延伸到零端点

设 $U_u$ 为单坐标中心化代价，$F(y)=y((\log y-1)^2+1)$，$P(y)=y-y\log y$，两函数在零点都取零。对任意非负路径 $y_u\to y$，[首项修正](Run18RateEndResult.lean)满足

$$\frac{U_u(y_u)-C F(y_u)}{u\log^2(1/u)}\longrightarrow a_* P(y).$$

[端点估计](Run18RateEndSmall.lean)覆盖整个闭区间 $[0,u^2]$。[合并证明](Run18RateEndPass.lean)允许路径反复跨过截断点。主项在移动点 $y_u$ 处计算。

[8 条定理](RateEnd18.tsv) · [公理审计](RateEnd18Audit.lean)。运行 `lake build RateEnd18` 和 `lake env lean RateEnd18Audit.lean`。

## 收缩截断点以上的加权比较

对正归一化概率 $y$ 记 $P(y)=y-y\log y$。从中心化代价中减去极限主项，除以 $R=u\log^2(1/u)$，再减去 $a_*P(y)$，将结果记作 $E(u,y)$。

对满足 $u^2\le x<y$ 且有有限极限的任意两个移动端点，[差值定理](Run18RateCostResult.lean)证明 $E(u,y)-E(u,x)\to0$。证明将[加权导数界](Run18RateCostWeighted.lean)代入[精确中值等式](Run18RateCostCompare.lean)，分母 $1+\log^2 t$ 在 $t=1$ 处仍为正。截断点本身另需估计。

[12 条定理](RateCost18.tsv) · [公理审计](RateCost18Audit.lean)。运行 `lake build RateCost18` 和 `lake env lean RateCost18Audit.lean`。

## 对数窗口内的曲率误差

记 $R=u\log^2(1/u)$，$C=(\zeta-1/2)/2$。[二次系数估计](Run18RateFixResult.lean)表明对窗口内任意移动参数都有

$$B(u,K+x)=C+o(R),\qquad |x|\le2\log(1/u).$$

证明先在实际自变量处估计[高斯曲率](Run18RateFixCurve.lean)，再换回共同中心 $K$ 的尺度。[熵项](Run18RateFixTilt.lean)通过中心斜率和指数因子表示。两项合并的精度允许把线性修正一直积分到归一化概率 $u^2$。

[24 条定理](RateFix18.tsv) · [公理审计](RateFix18Audit.lean)。运行 `lake build RateFix18` 和 `lake env lean RateFix18Audit.lean`。

## 泰勒展开线性系数的首项

令 $R=u\log^2(1/u)$，$u\downarrow0$。中心化尾部展开的[线性系数](Run18RateQuantResult.lean)满足

$$\frac{A(u)}{R}\longrightarrow a_*=\frac{e^\zeta}{4(2\zeta-1)^2}>0,$$

这里 $A$ 是 `tailtay18A`，$\zeta>1$ 满足 $e^\zeta=1+2\zeta$。沿任意 $uk$ 趋于正常数的路径，[分位数乘积余项](Run18RateQuantProduct.lean)都是 $o(R)$。这确定了对数坐标中线性系数的首项。宽度值的估计还需要二次系数的控制。

[9 条定理](RateQuant18.tsv) · [公理审计](RateQuant18Audit.lean)。运行 `lake build RateQuant18` 和 `lake env lean RateQuant18Audit.lean`。

## 对数尺度上中心残差的首项

令 $u=\alpha-1$，$L=\log(1/u)$，$R=uL^2$，并令 $\zeta>1$ 满足 $e^\zeta=1+2\zeta$。对定理 29 的移动中心 $K$，[中心残差极限](Run18RateScaleResidual.lean)为

$$\frac{e^{uK}-1-u(2K-\log(4\pi K)+1)}{uR}\longrightarrow\frac{e^\zeta}{2(2\zeta-1)^2}.$$

证明保留了指数函数二阶余项。偏移 $Q=\zeta-uK$ 满足 $Q=o(R)$，而 $Q^2/(uR)$ 有[正的极限](Run18RateScaleResult.lean)。此处的 $R$ 与概率尺度 $\rho$ 含义不同。实际转折位置仍需通过宽度比较确定。

[16 条定理](RateScale18.tsv) · [公理审计](RateScale18Audit.lean)。运行 `lake build RateScale18` 和 `lake env lean RateScale18Audit.lean`。

## 并列时的精确解数

固定 $N=c+2\ge4$，阶数从右侧充分接近一。在 $h=S$ 处，[带标签极大值解的数目](Run18PeakTieResult.lean)恰好为

$$N+N(N-1)k,$$

其中 $k>0$ 是实际胜出的三值参数数目，等于首个完备层的 $(1,1)$ 行权重。[三值族计数](Run18PeakTieSplit.lean)对任意完备层都成立，允许等尾族并列最优。两个解集[有限且不交](Run18PeakTieUnion.lean)。此结论无需假设 $k=1$。

[5 条定理](PeakTie18.tsv) · [公理审计](PeakTie18Audit.lean)。运行 `lake build PeakTie18` 和 `lake env lean PeakTie18Audit.lean`。

## 唯一极大值转折点处的两类解共存

固定 $N=c+2\ge4$，取充分小的 $u=\alpha-1>0$。[两个充要条件](Run18PeakRightResult.lean)同时适用于每个 $0<h\le\log 2$。

* 等尾最优解存在当且仅当 $h\le S$。
* 重数为 $(1,1,c)$ 的三值最优解存在当且仅当 $h\ge S$。

因此在 $S$ 处两类解同时最优。[紧性和极大值严格递增](Run18PeakRightClosed.lean)保证[双坐标闭条件](Run18PeakRightWinner.lean)在转折点处依然成立，排除了右侧分布族在极限中退化成等尾解的可能。三值族内部的唯一性、转折位置的收敛速率和三维情形仍待证明。

[5 条定理](PeakRight18.tsv) · [公理审计](PeakRight18Audit.lean)。运行 `lake build PeakRight18` 和 `lake env lean PeakRight18Audit.lean`。

## 用固定概率尺度分离两种最优形状

固定 $N=c+2\ge4$ 并取充分小的 $u>0$。在转折点 $S$ 处，等尾分布的归一化尾概率趋于 $M_*/(c+1)<1$，所以[等尾分布](Run18PeakPairResult.lean)中不可能有两个不同坐标同时达到 $\rho(u)$。

若 $|M(u,h)-M(u,S)|<u$ 且存在三值最优解，则[至少一个最优分布](Run18PeakPairLarge.lean)有两个坐标同时达到此尺度。所选三值分布的归一化第二大概率趋于严格大于一的值。固定 $u$ 时，[双坐标条件](Run18PeakPairBase.lean)是闭的。

[4 条定理](PeakPair18.tsv) · [公理审计](PeakPair18Audit.lean)。运行 `lake build PeakPair18` 和 `lake env lean PeakPair18Audit.lean`。

## 转折点处的等尾最优解

当 $c\ge1$ 且 $S$ 满足 `PeakCut18Shape` 时，[此熵处每个全支撑等尾分布都达到极大值](Run18PeakBoundaryResult.lean)。[左极限证明](Run18PeakBoundaryLeft.lean)将任意给定的三值竞争者保持形状参数不变，沿较低熵处的真实可行分布逼近。在极限处，它的宽度仍不超过等尾分布。

对 $N=c+2\ge4$ 和充分接近一的阶数，转折点定理已给出所需的 $S$。

[6 条定理](PeakBoundary18.tsv) · [公理审计](PeakBoundary18Audit.lean)。运行 `lake build PeakBoundary18` 和 `lake env lean PeakBoundary18Audit.lean`。

## 极大值形状的唯一转折点

固定 $N=c+2\ge4$，令 $u=\alpha-1$ 从右侧趋于零。将 $(0,\log 2]$ 中等尾分布达到极大值的熵的[上确界](Run18PeakCutEnds.lean)记作 $S$。[转折点定理](Run18PeakCutResult.lean)证明对充分小的 $u>0$，$S$ 是具有以下性质的唯一内点。

* $0<h<S$ 时恰有 $N$ 个带标签的等尾最优解，两种停止层数均为一。
* $S<h\le\log 2$ 时全部最优解均有三个不同的正值，重数为 $(1,1,c)$。

归一化位置 $M(u,S)$ 趋于 `splitgain18Threshold c`。此结论尚未判定 $h=S$ 处的形状。

[5 条定理](PeakCut18.tsv) · [公理审计](PeakCut18Audit.lean)。运行 `lake build PeakCut18` 和 `lake env lean PeakCut18Audit.lean`。

## 阶数趋于一时的极大值形状次序

固定 $N=c+2\ge4$。对充分小的 $u=\alpha-1>0$，[次序定理](Run18PeakSingleResult.lean)同时适用于所有 $0<h_1<h_2\le\log 2$。若较低熵处有三值最优解，则较高熵处全部最优解都是三值。若较高熵处有等尾最优解，则较低熵处每个首位标签恰好对应一个最优解。因此至多有一个熵值能使两种形状同时最优。

[排除证明](Run18PeakSingleExclude.lean)比较极限斜率，允许两个熵值任意接近。三值族内部的最优参数唯一性仍待证明。

[5 条定理](PeakSingle18.tsv) · [公理审计](PeakSingle18Audit.lean)。运行 `lake build PeakSingle18` 和 `lake env lean PeakSingle18Audit.lean`。

## 精确实现归一化割线斜率

设 $h_1<h_2$ 对应同一正的归一化质量极限。在 $h_1$ 处取一个指定非首位概率渐近为 $t\rho$ 的分布，其中 $t>0$。[存在定理](Run18PeakFitResult.lean)给出熵为 $h_2$ 的可行分布，使中心化宽度对归一化质量的真实割线斜率趋于 $\lambda(\log t)^2$。

[比值恒等式](Run18PeakFitRatio.lean)先将单分量比较和真实熵修正合并，再取极限。无需假定 $h_2-h_1$ 有正下界或最优价格可微。

[3 条定理](PeakFit18.tsv) · [公理审计](PeakFit18Audit.lean)。运行 `lake build PeakFit18` 和 `lake env lean PeakFit18Audit.lean`。

## 真实宽度在任意短区间上的割线

取首位和一个概率除以 $\rho$ 后趋于 $t>0$ 的小分量。若归一化质量趋于有限正数，则对任意严格有序且均趋于 $t$ 的两个归一化输入，[真实宽度经归一化和二元修正后的割线斜率](Run18PeakTransferResult.lean)均趋于 $\lambda(\log t)^2$，其中 $\lambda=(\zeta-1/2)/2$。

[误差估计](Run18PeakTransferGap.lean)使用较大的辅助区间，再以凹性和两侧界控制内部割线，无需把近似误差除以实际步长。精确的熵修正另行处理。

[6 条定理](PeakTransfer18.tsv) · [公理审计](PeakTransfer18Audit.lean)。运行 `lake build PeakTransfer18` 和 `lake env lean PeakTransfer18Audit.lean`。

## 只变动两个概率就能精确达到相邻熵值

令 $u\downarrow0$，设 $h_1<h_2$ 对应的归一化质量均趋于 $m>0$。在熵为 $h_1$ 的分布中，若指定的非首位概率除以 $\rho$ 趋于 $t>0$，就能[增大该概率并从首位扣除等量质量](Run18PeakReachResult.lean)，使熵**精确等于** $h_2$。改变后的归一化概率仍趋于 $t$。原分布无须最优。

[试探步长](Run18PeakReachStep.lean)取所需正增量的平方根。割线斜率趋于严格正数，保证试探后越过目标，进而由介值定理取到目标值。

[10 条定理](PeakReach18.tsv) · [公理审计](PeakReach18Audit.lean)。运行 `lake build PeakReach18` 和 `lake env lean PeakReach18Audit.lean`。

## 两坐标变分的归一化质量增量

设变化的两个坐标之和为 $w$，定义[函数](Run18PeakChargeBase.lean)

$$C(u,w,y)=\frac{1-(w-\rho y)^{1+u}-(\rho y)^{1+u}}{(1+u)\rho}.$$

其[差值](Run18PeakChargeIdentity.lean)乘以 $(1+u)/D(u)$ 恰为归一化质量增量。若固定坐标的总质量除以 $\rho$ 趋于有限值，两个归一化端点趋于同一正数，则以二元函数 $C(u,1,y)$ 替代原函数产生的[割线误差](Run18PeakChargeResult.lean)，即使乘上发散的宽度中心化系数仍趋于零。两个端点只须严格有序。

[11 条定理](PeakCharge18.tsv) · [公理审计](PeakCharge18Audit.lean)。运行 `lake build PeakCharge18` 和 `lake env lean PeakCharge18Audit.lean`。

## 在首位和一个小分量之间转移质量

取两个不同标签，将小分量改为 $\rho y$，由首位补偿，固定其他所有坐标。只要两个变化的坐标非负，[仿射变分](Run18PeakMoveLaw.lean)仍是概率分布。扣除固定坐标的二元成本后，[归一化宽度保持凹性](Run18PeakMoveConcave.lean)。

与光滑二元近似之间的[误差](Run18PeakMoveGap.lean)恰为各二元成本之和减去真实宽度后的归一化差值。若放大区间上的首位概率始终至少为二分之一，则可将[割线比较](Run18PeakMoveWindow.lean)归约到单个小分量的光滑模型，内部区间可任意短。

[10 条定理](PeakMove18.tsv) · [公理审计](PeakMove18Audit.lean)。运行 `lake build PeakMove18` 和 `lake env lean PeakMove18Audit.lean`。

## 假设极大分布形状逆转时的割线上界

固定 $N=c+2\ge4$。沿 $u\downarrow0$，假设 $0<h_1<h_2\le\log 2$，低熵处有三值极大分布，高熵处有等尾极大分布。从低熵处的**任一极大分布**到高熵处的**任一可行分布**，中心化宽度对归一化质量的[割线斜率](Run18PeakSlopeBound.lean)均不超过等尾分支的对应斜率。

[渐近上界](Run18PeakSlopeResult.lean)与 $\lambda(\log t)^2$ 之间有严格正的间隔，$\lambda=(\zeta-1/2)/2$，$t$ 为极限临界质量处的较大二次根。无需假定两个熵值之间有最小间距。此为逆转的必要条件，要排除逆转还需构造合适的可行变分。

[5 条定理](PeakSlope18.tsv) · [公理审计](PeakSlope18Audit.lean)。运行 `lake build PeakSlope18` 和 `lake env lean PeakSlope18Audit.lean`。

## 极限并列时三值分支的次大概率

固定 $N=c+2\ge3$。沿 $u\downarrow0$ 的任意三值极大分布序列，设归一化质量趋于 $m>0$。在[首两名条件](Run18BandTestChoose.lean)下，次大概率除以中心尺度后[收敛至](Run18PeakSeparateResult.lean)

$$t=\frac{m+\sqrt{m^2-4c}}{2}.$$

该结论包括极限临界点。若 $c>1$，[严格得分判据](Run18PeakSeparateExclude.lean)排除了三值分支在此处趋于等尾极限的可能。若 $c=1,m=2$，两种极限形状重合。有限阶下三值参数的唯一性仍待证明。

[4 条定理](PeakSeparate18.tsv) · [公理审计](PeakSeparate18Audit.lean)。运行 `lake build PeakSeparate18` 和 `lake env lean PeakSeparate18Audit.lean`。

## 极大分布形状可能逆转的区域

固定 $N=c+2\ge3$。任意大于一的阶数和 $0<h\le\log 2$ 下，[两种形状](Run18PeakPinBase.lean)中至少一种给出极大值。沿 $u\downarrow0$，若 $0<h_1\le h_2\le\log 2$，在 $h_1$ 处有三值极大分布，在 $h_2$ 处有等尾极大分布，则[两处的归一化质量均趋向极限临界值](Run18PeakPinResult.lean)。这涵盖 $h_1=h_2$ 时并列取胜的情形，无需预设归一化质量收敛或有界。

该结论缩小了可能发生逆转的范围，转折唯一性仍待证明。

[5 条定理](PeakPin18.tsv) · [公理审计](PeakPin18Audit.lean)。运行 `lake build PeakPin18` 和 `lake env lean PeakPin18Audit.lean`。

## 次临界区间直至零附近的极大值全集与停止层

固定 $N=c+2\ge3$，取严格低于极限临界值的 $m>0$。存在 $\delta>0$，对 $0<u\le\delta$ 和满足 $M(u,h)\le m$ 的**每个** $h>0$，[极值分类](Run18OrderFlatResult.lean)均成立，无需为 $M$ 规定正下界。此时 $h<\log 2$，极大分布恰有 $N$ 个，每个首位标签对应一个，[首位概率有显式表示，其他正概率相等](Run18PeakLaw.lean)。首次完整层和永久稳定层均为第 1 层。

[证明](Run18OrderFlatMove.lean)固定候选分布，在更低阶达到指定的归一化质量，再用严格的跨阶比较。阶数上界依赖于 $c,m$，尚未有效化。

[5 条定理](OrderFlat18.tsv) · [公理审计](OrderFlat18Audit.lean)。运行 `lake build OrderFlat18` 和 `lake env lean OrderFlat18Audit.lean`。

## 临界值以下极大分布的小概率完全相等

固定 $N=c+2\ge3$，令 $u\downarrow0$，归一化质量 $M$ 趋于零与[极限临界值](Run18SplitGainResult.lean)之间的 $m$。首位以外每个概率除以中心尺度均趋于 $m/(c+1)<1$，允许[标签变化](Run18ScoreFlatScale.lean)。得分判据进而给出有限阶下的[精确相等性](Run18ScoreFlatEqual.lean)。

在该开区间的任意紧集上，$u>0$ 充分小时，所有极大分布[一致具有](Run18ScoreFlatUniform.lean)一个大概率和 $c+1$ 个相等的小正概率。此步未给出 $u$ 的有效上界，也不含临界点。

[5 条定理](ScoreFlat18.tsv) · [公理审计](ScoreFlat18Audit.lean)。运行 `lake build ScoreFlat18` 和 `lake env lean ScoreFlat18Audit.lean`。

## 归一化次大概率小于一时的严格余量

在 $1+u$ 阶，记[中心尺度](Run18CenterLawBase.lean)为 $\rho(u)$。若最大概率趋于一，次大概率除以 $\rho(u)$ 后趋于 $d\in(0,1)$，则得分判据中[差值的极限](Run18ScoreCenterMargin.lean)为

$$(e^\zeta-2)(-\log d)>0,$$

其中 $\zeta$ 是 $e^\zeta=1+2\zeta$ 的正根。固定维数至少为三时，[驻点结论](Run18ScoreCenterResult.lean)给出首位以外各正分量最终完全相等。首两名标签和价格均可变化。本结论不覆盖 $d=1$。

[7 条定理](ScoreCenter18.tsv) · [公理审计](ScoreCenter18Audit.lean)。运行 `lake build ScoreCenter18` 和 `lake env lean ScoreCenter18Audit.lean`。

## 由得分不等式排除第三种正分量

设首两名价格差为 $x=v_i-v_j$，$z=-\log p_j$。在 $1+u$ 阶，若还存在更小的正概率，则[必要条件](Run18ScoreLimitForce.lean)要求价格差乘得分严格超过 $T=(\exp(u\log(p_i/p_j))-1)/u$。这个乘积的[上界](Run18ScoreLimitBound.lean)是 $z$ 处二元正态分位数与相应风险率的乘积，加一个在 $x\to\infty$ 时趋于零的显式误差。

[有限判据](Run18ScoreLimitTest.lean)直接比较两条界。固定维数至少为三，若驻点解沿 $u\downarrow0$ 的最大概率趋于一，且 $T$ 减去二元乘积的极限严格为正，则所有正小分量最终[完全相等](Run18ScoreLimitResult.lean)。本步以极限差为正作为前提。

[7 条定理](ScoreLimit18.tsv) · [公理审计](ScoreLimit18Audit.lean)。运行 `lake build ScoreLimit18` 和 `lake env lean ScoreLimit18Audit.lean`。

## 第二名得分的精确主项上界

设驻点价格解中两个不同正概率标签的价格差为 $x=v_i-v_j$，除 $i$ 外的概率都不超过 $p_j$。记 $s(x)=\varphi(-x/\sqrt2)/(\sqrt2\,\Phi(-x/\sqrt2))$。[得分估计](Run18ScoreMeanResult.lean)给出

$$\operatorname{gaussianM}(p,v,-v_j)(1-Ne^{4-x})\le s(x)+e^{4-x}.$$

证明先用正负两个高斯指数倾斜项对[单侧不等式](Run18ScoreMeanPoint.lean)积分，再在零点取右导数。无需预设不同小分量之间存在统一的正间隔。

[6 条定理](ScoreMean18.tsv) · [公理审计](ScoreMean18Audit.lean)。运行 `lake build ScoreMean18` 和 `lake env lean ScoreMean18Audit.lean`。

## 第二名获胜概率的相对误差

设有限分布在 $a>1$ 阶有满足驻点条件的价格解。取两个不同的正概率标签 $i,j$，除 $p_i$ 外的概率都不超过 $p_j$。令 $x=v_i-v_j$，$B(x)=\Phi(-x/\sqrt2)$。对 $N$ 个标签，[获胜概率估计](Run18ScoreOddsResult.lean)为

$$B(x)(1-Ne^{4-x})\le p_j\le B(x).$$

[逐点损失](Run18ScoreOddsDensity.lean)由一个高斯指数倾斜项控制。允许其他标签有零分量或并列。间隙较小时下界可能为负，这一界用于固定维数且 $x$ 趋大的相对误差分析。

[9 条定理](ScoreOdds18.tsv) · [公理审计](ScoreOdds18Audit.lean)。运行 `lake build ScoreOdds18` 和 `lake env lean ScoreOdds18Audit.lean`。

## 超过固定临界质量后的全部极大值解

固定 $N=c+2\ge3$，取严格高于相应[极限转变值](Run18SplitGainResult.lean)的 $m>0$。对所有充分小的 $u>0$，[上侧定理](Run18OrderSplitResult.lean)同时覆盖满足 $M(u,h)\ge m$ 的**每一个** $0<h\le\log 2$，无需给 $M$ 指定固定上界。所有极大值解有三种不同正分量，重数为 $(1,1,N-2)$。

[解数](Run18OrderSplitCount.lean)为 $N(N-1)k$，其中 $k>0$ 是获胜参数个数，由首个完整层计算。本结论尚未确定 $k=1$，也未处理极限临界值本身及其下侧区域。

[7 条定理](OrderSplit18.tsv) · [公理审计](OrderSplit18Audit.lean)。运行 `lake build OrderSplit18` 和 `lake env lean OrderSplit18Audit.lean`。

## 高斯宽度极大值解向较高阶传递

若一个全支撑分布有一个最大分量，其余分量相等，且在 $a>1$ 阶自身熵处使高斯宽度最大，则对每个 $u>a$，在这个分布的 $u$ 阶熵处，[全部极大值解](Run18OrderMaxResult.lean)恰为它的置换轨道。允许原阶数下还存在其他并列形状。

当 $N\ge3$ 且 $0<h\le\log 2$ 时，任何大于一的阶数下只有[两种可能](Run18OrderMaxOptions.lean)，即上述等尾形状，或三种不同正分量的重数为 $(1,1,N-2)$。沿候选分布升阶后若已知全部极大值解都有三种正分量，即可在原阶数排除该等尾候选解。

[7 条定理](OrderMax18.tsv) · [公理审计](OrderMax18Audit.lean)。运行 `lake build OrderMax18` 和 `lake env lean OrderMax18Audit.lean`。

## 与全支撑等尾分布的跨阶严格比较

跨阶熵的锐界已有 [Sakai 与 Iwata 的定理 2，式 (252)–(253)](https://arxiv.org/pdf/1605.00019#page=23)。这里形式化其中关于一个最大分量且其余分量相等的一侧，范围限于大于一的有限阶数，并给出其他形状下的严格性证明。

设 $q$ 有一个最大分量，其他位置均为相等的正数。若 $a>1$，$H_a(p)=H_a(q)$，且 $p$ 不具备上述形状，则[严格比较](Run18OrderPeakResult.lean)给出 $1<v<a$ 时 $H_v(p)<H_v(q)$，$v>a$ 时 $H_v(p)>H_v(q)$。允许 $p$ 具有零分量。证明结合了[最大分量的严格界](Run18OrderPeakStrict.lean)和[两点插值](Orbit12Chord.lean)。

[6 条定理](OrderPeak18.tsv) · [公理审计](OrderPeak18Audit.lean)。运行 `lake build OrderPeak18` 和 `lake env lean OrderPeak18Audit.lean`。

## 由实际最小值解计数支撑转变

对每个固定的 $N\ge2$ 及所有充分小的 $u>0$，[支撑定理](Run18OrderCountResult.lean)按两个实际高斯宽度最小值解的正支撑数不同来定义转变。在 $(0,\log N)$ 内恰有 $N-2$ 个这样的熵。对每个 $r=2,\ldots,N-1$，支撑数 $r$ 和 $r+1$ 在[唯一一个熵](Run18OrderCountUnique.lean)处并列，且没有其他支撑数参与。

在任意内点熵处，所有可能的支撑数由同一张表的严格与非严格前缀计数各加二给出。若 $x<y$，$x$ 处任一最小值解的支撑数都不超过 $y$ 处任一最小值解的支撑数，并列选取也包括在内。此处尚未涉及转变位置的定量余项或极大值一侧。

[7 条定理](OrderCount18.tsv) · [公理审计](OrderCount18Audit.lean)。运行 `lake build OrderCount18` 和 `lake env lean OrderCount18Audit.lean`。

## 近一阶时整个开熵区间上的最小值解集

固定维数 $N=n+1\ge2$，任给 $\varepsilon>0$，对所有充分小的 $u>0$，[全区间分类](Run18OrderOuterResult.lean)给出严格递增的 $N-2$ 个转变熵。第 $r$ 个转变熵的归一化质量与 $e\sqrt{r(r+1)}$ 的距离小于 $\varepsilon$。同一张表同时适用于**每个** $0<h<\log N$。

令 $k=1+\#\{H_i<h\}$，$l=1+\#\{H_i\le h\}$。由[解集公式](Run18TraceStairProfile.lean)，全部最小值解恰为具有一个最大分量及 $k$ 或 $l$ 个相等的正小分量、其余补零的可行分布。若 $k=l$，带标签解数为 $N\binom{N-1}k$。否则 $l=k+1$，解数为 $N\binom Nl$。分类依赖隐式转变熵，尚未给出阶数的数值门槛或转变位置的收敛速率。

[8 条定理](OrderOuter18.tsv) · [公理审计](OrderOuter18Audit.lean)。运行 `lake build OrderOuter18` 和 `lake env lean OrderOuter18Audit.lean`。

## 正熵充分小时归一化质量两端的分类

固定维数 $n+1$，$n\ge1$，令 $c_j=e\sqrt{j(j+1)}$，$b_j=(c_j+c_{j+1})/2$。存在 $\eta>0$，使得对所有充分小的 $u>0$，[端点分类](Run18OrderLevelResult.lean)同时适用于每个 $0<h<\eta$。

若 $M(u,h)\le b_0$，全部最小值解组成一个二点支撑的置换轨道。若 $M(u,h)\ge b_{n-1}$，全部最小值解组成一个全支撑轨道，有一个最大分量和 $n$ 个相等的小分量。[传递证明](Run18OrderLevelMove.lean)沿可行端点分布改变阶数。两个区域都含各自的有限边界，允许 $n=1$ 时两边界重合。

[7 条定理](OrderLevel18.tsv) · [公理审计](OrderLevel18Audit.lean)。运行 `lake build OrderLevel18` 和 `lake env lean OrderLevel18Audit.lean`。

## 升阶穿越的显式熵上界

任取有限分布 $p$ 和 $u>0$，令 $h=H_{1+u}(p)$。[幂和估计](Run18OrderUpperBound.lean)证明对每个 $v>0$ 都有 $1-\sum_i p_i^{1+v}\le (1+v)h$，上界与维数无关。

取 $0<u\le v$，假设 $0<w\le v$ 上 $D(w)>0$。若 $0<x<M(u,h)$ 且 $h<xD(v)\rho(v)/(1+v)$，则[升阶穿越定理](Run18OrderUpperResult.lean)给出某个 $u<w<v$ 使得 $M(w,H_{1+w}(p))=x$。一旦选定目标和上端点，熵上界可以直接写出。

[4 条定理](OrderUpper18.tsv) · [公理审计](OrderUpper18Audit.lean)。运行 `lake build OrderUpper18` 和 `lake env lean OrderUpper18Audit.lean`。

## 降低阶数时达到指定质量水平

在非空有限字母表上固定一个分布，设其 $1+u$ 阶熵 $h$ 为正，$u>0$，且 $0<v\le u$ 上归一化因子 $D(v)$ 恒正。对任意正目标 $x>M(u,h)$，[降阶穿越定理](Run18OrderPathResult.lean)给出严格介于零和 $u$ 之间的 $v$，满足 $M(v,H_{1+v}(p))=x$。

[趋向一阶时的估计](Run18OrderPathEscape.lean)用到该固定分布所有原子的一个严格小于一的上界。[连续性证明](Run18OrderPathContinuity.lean)允许分量取零。结论只断言内部交点存在。

[9 条定理](OrderPath18.tsv) · [公理审计](OrderPath18Audit.lean)。运行 `lake build OrderPath18` 和 `lake env lean OrderPath18Audit.lean`。

## 沿同一分布传递最优支撑

固定有限维 $n+1$，$n\ge 1$。设某分布在 $1+v$ 阶自身熵处使高斯宽度最小。在它的 $1+u$ 阶熵处，若所比较的最小值解都只有一个最大分量且其余正分量各自相等，则在 $0<v<u$ 时新解的[小分量数](Run18OrderMoveMove.lean)均不超过原数，在 $0<u<v$ 时均不少于原数。

新熵在 $(0,\log 2)$ 内时，全部最小值解都有上述形状。[端点传递定理](Run18OrderMoveResult.lean)把二点支撑的完整最优类传到较高阶，把全支撑的完整最优类传到较低阶，两种情形各为一个置换轨道。比较时在同一个固定分布上分别计算各阶的熵。

[5 条定理](OrderMove18.tsv) · [公理审计](OrderMove18Audit.lean)。运行 `lake build OrderMove18` 和 `lake env lean OrderMove18Audit.lean`。

## 两个固定分布的 Rényi 熵随阶数严格交叉

在同一有限字母表上，两个分布各有一个最大分量，其余正分量各自相等，个数分别为 $0<k<l$。若两者在 $1+u>1$ 阶等熵，则[阶数比较定理](Run18OrderGapResult.lean)证明，在 $(1,1+u)$ 内前者的熵严格较小，在所有更高阶数上前者的熵严格较大。支撑外允许有零分量。

证明先利用等熵确定[两组分量大小的相对位置](Run18OrderGapNested.lean)，再比较幂函数与弦线。改变阶数时固定两个分布，结论无需假设 $u$ 充分小。

[12 条定理](OrderGap18.tsv) · [公理审计](OrderGap18Audit.lean)。运行 `lake build OrderGap18` 和 `lake env lean OrderGap18Audit.lean`。

## 任意选取最优分布时的支撑数顺序

对任意固定有限维 $n+1$，$n\ge1$，固定正的归一化质量紧集，当 $u>0$ 充分小时，[支撑数定理](Run18TraceSupportResult.lean)直接比较正概率支撑的基数。若 $h_1<h_2$，在 $h_1$ 处任取一个全局最小值解，它的支撑数都不超过 $h_2$ 处任意一个全局最小值解的支撑数。

[全部支撑数](Run18TraceSupportExplicit.lean)由严格低于给定熵和不高于给定熵的转变点数分别加二得到。加二计入最大分量和第一个小分量。并列时无需指定优先选择哪个最优解。结论的范围为归一化质量的固定正紧集。

[5 条定理](TraceSupport18.tsv) · [公理审计](TraceSupport18Audit.lean)。运行 `lake build TraceSupport18` 和 `lake env lean TraceSupport18Audit.lean`。

## 指定区间内下转变的精确数目

固定维数 $n+1$ 和端点避开理论切点的闭区间 $[x,y]\subset(0,\infty)$。[事件集合](Run18TraceIntervalSet.lean)包含归一化质量落在该区间内、且存在两个支撑数不同的全局最小值解的全部熵值。

任给 $\varepsilon>0$，当 $u>0$ 充分小时，[双射定理](Run18TraceIntervalResult.lean)将这个集合与满足 $x<e\sqrt{j(j+1)}<y$ 的所有 $1\le j<n$ 一一对应。实际归一化质量严格位于区间内部，距对应理论切点小于 $\varepsilon$。证明同时控制[两个端点的间隔](Run18TraceIntervalSafe.lean)，并保留并列时的两个相邻最优形状。本节尚未给出位移速率。

[7 条定理](TraceInterval18.tsv) · [公理审计](TraceInterval18Audit.lean)。运行 `lake build TraceInterval18` 和 `lake env lean TraceInterval18Audit.lean`。

## 临界尺度下最小值的精确转变顺序

固定 $n\ge1$ 和归一化质量的紧集 $J\subset (0,\infty)$。给定 $\varepsilon>0$，当 $u=\alpha-1>0$ 充分小时，[分类定理](Run18TraceStairResult.lean)在 $n+1$ 维给出同一组严格递增的实际并列熵 $H_1,\ldots,H_{n-1}$。每个 $M(u,H_j)$ 距离 $e\sqrt{j(j+1)}$ 小于 $\varepsilon$。在 $M(u,h)\in J$ 的每个熵值处，最小值的所有**支撑数**为

$$
2+\#\{j:H_j<h\},\qquad 2+\#\{j:H_j\le h\}.
$$

两数相同表示一个支撑数，恰在所列并列点有两个相邻支撑数。每个最优分布具有一个最大分量，其余正分量相等。[分布分类](Run18TraceStairProfile.lean)给出全部带标号最优分布和总数。[顺序结论](Run18TraceStairOrder.lean)允许在两个熵值处各任选一个最优解，较小熵对应的支撑数都不超过较大熵对应的支撑数。阶数门槛和转变熵目前以存在性给出。转变位移的速率与最大值转变仍需另证。

[12 条定理](TraceStair18.tsv) · [公理审计](TraceStair18Audit.lean)。运行 `lake build TraceStair18` 和 `lake env lean TraceStair18Audit.lean`。

## 根据有序转变熵恢复支撑数

设相邻分支的转变熵组成严格递增的列表 $H$。令 $r_-=1+\#\{i:H_i<h\}$，$r_+=1+\#\{i:H_i\le h\}$。这两个数统计小分量的个数。加上最大分量后，支撑数各多一。

[确定性结论](Run18TraceRankResult.lean)假设[相邻分支的比较](Run18TraceRankSides.lean)与 $H$ 一致，并已有一对有效的最优行号。证明给出该行号对恰为 $(r_-,r_+)$。唯一最优时，利用[相邻比较](Run18TraceRankBracket.lean)确定所在区间。恰在转变点时，[计数公式](Run18TraceRankIndex.lean)保留两个行号。下一步是在整个紧集上同时验证前提。

[7 条定理](TraceRank18.tsv) · [公理审计](TraceRank18Audit.lean)。运行 `lake build TraceRank18` 和 `lake env lean TraceRank18Audit.lean`。

## 任意两个固定支撑分支的单交叉定理

记 $W_r(1+u,h)$ 为一个最大分量和 $r$ 个相等小分量组成的分布的宽度。固定 $1\le r<s$ 和紧集 $J\subset(0,\infty)$，存在 $\delta>0$，使得 $0<u<\delta$ 时有如下结论。取 $h_1<h_2$，二者的归一化质量都属于 $J$。若在 $h_1$ 处 $W_s\le W_r$，则在 $h_2$ 处 $W_s<W_r$。因此两分支[至多相等一次](Run18TraceCrossResult.lean)，也允许不相邻的支撑数。若存在交点，则在指定范围内，交点以下较小支撑的宽度严格较小，交点以上较大支撑的宽度严格较小。

令 $m_*=e\sqrt{rs}$，$A=2c\log(s/r)>0$。中心化之差 $Z_r-Z_s$ 的[极限](Run18TraceCrossValue.lean)为 $A m\log(m/m_*)$。若有逆序，两点的极限质量都必须等于 $m_*$。该处的[极限斜率](Run18TraceCrossSlope.lean)为 $A$，从而[排除逆序](Run18TraceCrossExclude.lean)。[紧性论证](Run18TraceCrossUniform.lean)给出一致结论。这里未给出数值门槛，非相邻分支相等也不保证全局最优。

[17 条定理](TraceCross18.tsv) · [公理审计](TraceCross18Audit.lean)。运行 `lake build TraceCross18` 和 `lake env lean TraceCross18Audit.lean`。

## 归一化熵坐标中的分支斜率

设有 $n\ge1$ 个相等的小分量，$0<h<\log 2$。[坐标公式](Run18TraceChartExact.lean)根据熵恢复对应分布。每个小分量的缩放质量随熵严格递增。当 $M\to m>0$ 且 $u=\alpha-1\downarrow0$ 时，它趋于 $m/n$。

取同一阶数下严格有序的两个熵值，两者对应的 $M$ 都趋于 $m>0$。[中心化宽度分支对 $M$ 的割线斜率](Run18TraceChartResult.lean)趋于 $c\log^2(m/n)$。[精确比值公式](Run18TraceChartRatio.lean)在取极限前消去质量增量，因此两点可以任意接近。

[10 条定理](TraceChart18.tsv) · [公理审计](TraceChart18Audit.lean)。运行 `lake build TraceChart18` 和 `lake env lean TraceChart18Audit.lean`。

## 真实高斯宽度中心化后的割线极限

固定正整数个小分量。当 $u=\alpha-1\downarrow0$ 且两个严格有序的质量参数趋于同一个正数 $v$ 时，[中心化宽度按每个小分量计算的割线斜率](Run18TraceTransferResult.lean)趋于 $c(\log v)^2$。两点间距可以比二元近似误差更快地趋于零。

对该分布族的任意正极限质量路径，[熵变量极限](Run18TraceTransferMass.lean)保证此前的重叠误差估计适用，给出 $o(K^{-3})$ 的[误差界](Run18TraceTransferGap.lean)。在扩大的区间上利用[曲率控制](Run18TraceTransferWindow.lean)，即可把光滑上界的斜率极限传给真实宽度。本节的自变量是小分量的缩放质量。

[7 条定理](TraceTransfer18.tsv) · [公理审计](TraceTransfer18Audit.lean)。运行 `lake build TraceTransfer18` 和 `lake env lean TraceTransfer18Audit.lean`。

## 二元上界的导数极限

把宽度替换成二元宽度之和，同时保留完整分布的熵修正。所得中心化上界对缩放质量的[导数](Run18TraceScaleDerivative.lean)分成逆尾函数项和最大分量引起的修正。当 $u=\alpha-1\downarrow0$，质量参数趋于任意正数 $v$ 时，[修正项趋于零](Run18TraceScaleError.lean)。

按每个小分量计算，[导数极限](Run18TraceScaleResult.lean)为 $c(\log v)^2$，其中 $c=(\zeta-1/2)/2$。[辅助长度](Run18TraceScaleShift.lean) $K^{-3}$ 及其与固定正区间上曲率界的乘积都趋于零。本节计算的对象为光滑上界。

[9 条定理](TraceScale18.tsv) · [公理审计](TraceScale18Audit.lean)。运行 `lake build TraceScale18` 和 `lake env lean TraceScale18Audit.lean`。

## 归一化熵函数的斜率和曲率

令 $u=\alpha-1$，$y$ 为 $n\ge1$ 个小分量各自的缩放质量。对每个 $u>0$，[归一化熵函数](Run18TraceLawCost.lean)在可行区间上[严格递增](Run18TraceChargeOrder.lean)，导数为 $(1-n\rho y)^u-(\rho y)^u$。当 $0<u\le1$ 时，[二阶导数](Run18TraceChargeCurvature.lean)介于 $-2/y$ 与零之间。

当 $u\downarrow0$ 且两个有序质量参数趋于同一正数时，[割线斜率](Run18TraceChargeResult.lean)趋于 $1-\exp(-\zeta)>0$。证明允许两点以任意速度靠近。高斯宽度对应的极限仍需另证。

[17 条定理](TraceCharge18.tsv) · [公理审计](TraceCharge18Audit.lean)。运行 `lake build TraceCharge18` 和 `lake env lean TraceCharge18Audit.lean`。

## 用同一质量坐标表示单个最大分量的分布族

设 $n$ 个小分量各有质量 $\rho y$，其余质量全部交给一个最大分量。当 Rényi 阶数从右侧趋于一时，任意固定的正紧区间最终都包含在[可行区间](Run18TraceLawRange.lean)内。中心化之前的[缩放宽度](Run18TraceLawCost.lean)关于 $y$ 是凹函数。[中心化宽度](Run18TraceLawResult.lean)有二元近似给出的上界，差值有精确表达式。

[两条恒等式](Run18TraceLawProfile.lean)把每个小分量对应的量换算成归一化熵变量和中心化分支宽度。当 $K>0$ 时，固定熵下不同支撑数的分支经过同一仿射变换后次序保持不变。证明无需假设原宽度可微。

[22 条定理](TraceLaw18.tsv) · [公理审计](TraceLaw18Audit.lean)。运行 `lake build TraceLaw18` 和 `lake env lean TraceLaw18Audit.lean`。

## 光滑近似的割线估计

这是一组辅助实分析引理。设 $V=A-B$，其中 $A$ 为凹函数且 $B''\ge-D$，可微函数 $U$ 从上方逼近 $V$。分别把区间 $x<y$ 向右或向左延伸 $\delta>0$。[双边估计](Run18SecantBounds.lean)用 $U$ 的两条较长割线控制 $V$ 的斜率，误差由 $D\delta$ 和延伸端点处的误差除以 $\delta$ 控制，误差项无需除以 $y-x$。

若 $D\delta\to0$，附近路径上的近似误差为 $o(\delta)$，且 $U$ 的导数沿这些路径收敛，[极限定理](Run18SecantResult.lean)允许端点以任意速度靠近。[局部条件](Run18SecantWindow.lean)已列明。该引理本身尚未证明高斯问题中转变点的唯一性。

[14 条定理](Secant18.tsv) · [公理审计](Secant18Audit.lean)。运行 `lake build Secant18` 和 `lake env lean Secant18Audit.lean`。

## 覆盖下转变窗口的双候选判据

固定任意正紧集 $K\subset(0,\infty)$ 和容差 $\varepsilon>0$。[统一的小阶数门槛](Run18TailZoneResult.lean)覆盖全部 $M\in K$。尾坐标数为 $n$，记 $c_j=e\sqrt{j(j+1)}$，$b_j=(c_j+c_{j+1})/2$，由当前 $M$ 算出下转变的整数判据 $r$。若 $M<b_{r-1}$ 则置 $d=r-1$，否则置 $d=r$。[这一步](Run18TailZoneFind.lean)直接定位唯一可能的窗口。

若 $1\le d<n$、$b_{d-1}<M<b_d$ 且 $|M-c_d|<\varepsilon$，则[比较](Run18TailZoneDecision.lean)较小正坐标数分别为 $d,d+1$ 的两个精确宽度，保留所有胜者。其他情形只取 $r$。输出确定[全部带标签的最小值分布及其个数](Run18TailZoneCount.lean)。精确宽度比较可能用到隐式实函数，证明尚未给出 $\beta$ 的有效数值门槛。

[15 条定理](TailZone18.tsv) · [公理审计](TailZone18Audit.lean)。运行 `lake build TailZone18` 和 `lake env lean TailZone18Audit.lean`。

## 全部相邻最小值支撑同时出现并列

固定原维数 $N\ge3$。对任意 $\varepsilon>0$，存在共同的 $\delta>0$，使每个 $0<\beta<\delta$ 都能在 $(0,\log 2)$ 内选出 $N-2$ 个[严格递增的熵值](Run18TailTieResult.lean)。在第 $r$ 个熵值处，当前 $M$ 与 $e\sqrt{r(r+1)}$ 之差的绝对值小于 $\varepsilon$。此时恰有两个最小值置换轨道，都有一个最大坐标，较小正坐标数分别为 $r$ 和 $r+1$。两者的[不交并](Run18TailTieAll.lean)共含[恰好](Run18TailTieCount.lean) $N\binom{N}{r+1}$ 个带标签的分布。

[互不重叠的窗口](Run18TailTieWindow.lean)与 $M$ 对熵的严格单调性保证选出的并列点彼此不同。因此不同并列点至少有 $N-2$ 个。推论 30 中的个数上界、位移速率及最大值转变尚待证明。

[16 条定理](TailTie18.tsv) · [公理审计](TailTie18Audit.lean)。运行 `lake build TailTie18` 和 `lake env lean TailTie18Audit.lean`。

## 相邻最小值支撑的实际并列

对任意阶数 $a>1$，固定一个最大坐标和较小正坐标数后，[宽度曲线](Run18TailBranchProfile.lean)在熵区间 $(0,\log 2)$ 上连续。补零和置换后仍得到[原高斯宽度](Run18TailBranchFeasible.lean)。若最小值只可能出现在两个候选支撑上，[比较这两条曲线](Run18TailBranchPair.lean)就是充要判据，包含并列情形。

取两个避开下转变点的正参数 $x<y$，在两端分别得到相邻整数 $r,r+1$。对充分小的 $\beta$，[区间定理](Run18TailBranchInterval.lean)在整个 $[x,y]$ 上排除其他重数。[交点定理](Run18TailBranchResult.lean)给出一个熵值，使 $M\in(x,y)$ 且两种支撑同时取到全局最小值。并列点的唯一性仍待证明。

[15 条定理](TailBranch18.tsv) · [公理审计](TailBranch18Audit.lean)。运行 `lake build TailBranch18` 和 `lake env lean TailBranch18Audit.lean`。

## 上转变以上的精确最大值重数

原维数为 $n=c+2$，其中 $c\ge1$。在定理 29 上转变点严格以上的任意正紧集内，$\beta$ 充分小时，每个最大值分布都具有全支撑和三个不同的正概率，按从大到小的重数为 $(1,1,c)$。[尾部最大坐标唯一性](Run18TailSplitNear.lean)也适用于中心化误差趋零的近似最大值。对精确最大值，[重数定理](Run18TailSplitShape.lean)进一步使用了三值上界。

[一致计数](Run18TailSplitResult.lean)为 $n(n-1)k$，其中 $k\ge1$ 是该行的获胜参数数目，可在[首个完整层](Run18TailSplitLayer.lean)计算。该结论允许行内并列。统一证明 $k=1$、处理等值侧及定位实际转变仍需进一步工作。

[14 条定理](TailSplit18.tsv) · [公理审计](TailSplit18Audit.lean)。运行 `lake build TailSplit18` 和 `lake env lean TailSplit18Audit.lean`。

## 一致支撑公式和带标签最小值的个数

固定原维数 $d+1$，取避开下转变点的任意紧集 $K\subset(0,\infty)$。[一致分类定理](Run18TailRegionResult.lean)给出一个共同的 $\delta>0$，对所有 $0<\beta<\delta$ 和所有使 $M\in K$ 的熵同时适用。把当前 $M$ 代入 $r=\min(d,\lceil(\sqrt{1+4(M/e)^2}-1)/2\rceil)$，最小值分布的支撑数恰为 $1+r$，由一个最大坐标和 $r$ 个相等的较小正坐标构成。[带标签的解数](Run18TailRegionCount.lean)恰为 $(d+1)\binom{d}{r}$。

[区间结论](Run18TailRegionBand.lean)允许正闭区间内部出现下转变点。只要两个端点避开下转变，最优较小正坐标数就在两个端点给出的整数之间。统一门槛为存在性结论。

[15 条定理](TailRegion18.tsv) · [公理审计](TailRegion18Audit.lean)。运行 `lake build TailRegion18` 和 `lake env lean TailRegion18Audit.lean`。

## 定理 29 下转变附近的精确最小值重数

固定原维数 $d+1\ge2$，设 $\beta\to0^+$ 且 $M\to m>0$。令 $r=\min(d,\lceil(\sqrt{1+4(m/e)^2}-1)/2\rceil)$。若 $m$ 避开 $e\sqrt{j(j+1)}$（$1\le j<d$），则对充分小的 $\beta$，[精确最小值判据](Run18TailFlatResult.lean)对给定熵的全部可行分布同时成立。最小值分布恰有一个最大坐标、$r$ 个相等的较小正坐标和 $d-r$ 个零坐标，且[在置换意义下唯一](Run18TailFlatOrbit.lean)。

[熵低于 $\log 2$ 时的两值结构](Run18TailFlatPattern.lean)与[删除恒等式](Run18TailFlatDelete.lean)排除了额外正坐标趋于零的问题。[有限标签论证](Run18TailFlatFilter.lean)把极限整数判据传递到实际支撑。若 $m=e\sqrt{j(j+1)}$，则较小正坐标数最终只能为 $j$ 或 $j+1$。是否并列及实际转变位置仍需证明。

[17 条定理](TailFlat18.tsv) · [公理审计](TailFlat18Audit.lean)。运行 `lake build TailFlat18` 和 `lake env lean TailFlat18Audit.lean`。

## 最大宽度和最小宽度之差的首项

固定原维数 $d+1$，取 $\beta\to0^+$ 且 $M\to m>0$。中心化后的[最小值](Run18TailAnswerMinimum.lean)和[最大值](Run18TailAnswerMaximum.lean)分别趋于 $cF_{\min}(m)$ 和 $cF_{\max}(m)$，其中 $c=(\zeta-1/2)/2$。两式都包含转变点。[原维数为二](Run18TailAnswerBinary.lean)时两个极限相同。

当 $d\ge2$ 时，[显式系数](Run18TailAnswerCoefficient.lean) $C_d(m)=c(F_{\max}(m)-F_{\min}(m))$ 严格为正。[比值极限](Run18TailAnswerResult.lean)给出原宽度差的等价式 $W_{\max}-W_{\min}\sim C_d(m)\rho/K^{3/2}$，无需选定极值分布，也无需指定 $M$ 的收敛速度。

[14 条定理](TailAnswer18.tsv) · [公理审计](TailAnswer18Audit.lean)。运行 `lake build TailAnswer18` 和 `lake env lean TailAnswer18Audit.lean`。

## 极值分布的极限分类

固定任意有限维数，令 $\beta\to0^+$，$M\to m>0$。删去任意一个最大概率，其余坐标除以 $\rho$。无论求最大值还是最小值，所得尾向量的每个极限都在 $\sum_i y_i=m,\ y_i\ge0$ 上优化 $F(y)=\sum_i f(y_i)$。[显式分类](Run18TailTransferClass.lean)覆盖下转变点的相邻支撑和上转变点的等值、分裂形状。

[恢复定理](Run18TailTransferRecover.lean)在原熵约束上同时实现每个可行极限向量及其中心化目标值。[极限比较](Run18TailTransferLimit.lean)也适用于中心化目标误差趋零的近似极值，即原宽度误差为 $o(\rho/K^{3/2})$。[目标值收敛](Run18TailTransferScore.lean)无需选取子列，[尾向量到极限最优解集的最大范数距离](Run18TailTransferResult.lean)趋于零，允许出现并列。

这验证了定理 29 的极限点断言。有限阶数的精确重数、唯一性和转变点位移仍需进一步证明。

[15 条声明](TailTransfer18.tsv) · [公理审计](TailTransfer18Audit.lean)。运行 `lake build TailTransfer18` 和 `lake env lean TailTransfer18Audit.lean`。

## 精确熵约束下高斯宽度的一致逼近

设 $W(p)$ 为高斯宽度，$H_{1+\beta}(p)=h$，$B=(1-e^{-\beta h})/\rho$，$c=(\zeta-1/2)/2$。当 $K>0$ 时，中心化目标

$$Z(p)=K^{3/2}\left(\frac{W(p)}{\rho}-R\frac B{1+\beta}\right)$$

[保持排序](Run18TailWidthBase.lean)。删去任意最大坐标，其余除以 $\rho$ 得到 $y$。记 $F(y)=\sum_i f(y_i)$。若 $\beta\to0^+$ 且 $M\to m>0$，则由[精确分解](Run18TailWidthIdentity.lean)可得

$$Z(p)-cF(y)\to0.$$

该收敛对[每个固定维数的所有可行分布](Run18TailWidthFixed.lean)一致成立。对任意固定 $a<1/6$，[误差除以原维数](Run18TailWidthUniform.lean)后对所有 $n\le e^{aK}$ 一致趋零，包含 $\beta\log n\to\ell<\zeta/6$ 的[变化维数](Run18TailWidthAverage.lean)。

同一熵水平下两个固定维数分布若有极限尾向量 $v,w$，[放大后的高斯宽度差](Run18TailWidthCompare.lean) $K^{3/2}(W(p)-W(q))/\rho$ 趋于 $c(F(v)-F(w))$。[严格比较](Run18TailWidthResult.lean)可传递到路径上充分小的阶数增量。极限值相等时仍需另外论证。

[14 条声明](TailWidth18.tsv) · [公理审计](TailWidth18Audit.lean)。运行 `lake build TailWidth18` 和 `lake env lean TailWidth18Audit.lean`。

## 熵修正与重叠误差的统一控制

设 $E$ 为熵余项，$L=1-e^{-\zeta}$。在放大后的目标中，熵修正项为 $A=K^{3/2}R E/(1+\beta)$。若在熵约束下有 $(1-p_j)/\rho\to m$，则[精确极限](Run18TailCorrectLimit.lean)为

$$A/(K\rho)\to \zeta m^2/L.$$

进一步设 $M\to m>0$，$j$ 对应一个最大坐标。对每个固定整数 $q\ge0$，[熵修正项](Run18TailCorrectUniform.lean)满足 $K^q A\to0$，对所有有限维同时成立。记 $D$ 为其余坐标二元宽度之和减去高斯宽度。对任意固定 $a<1/6$，[重叠估计](Run18TailCorrectAlphabet.lean)与[合并估计](Run18TailCorrectResult.lean)给出

$$K^q K^{3/2}D/\rho\to0,\qquad K^q(A-K^{3/2}D/\rho)\to0.$$

这两个极限对维数 $n\le e^{aK}$ 的所有可行分布一致成立。

[17 条声明](TailCorrect18.tsv) · [公理审计](TailCorrect18Audit.lean)。运行 `lake build TailCorrect18` 和 `lake env lean TailCorrect18Audit.lean`。

## 熵余项的精确首项系数

从 $H_{1+\beta}=h$ 的概率向量中任取坐标 $p_j=x$，其余令 $y_i=p_i/\rho$，用 $C$ 表示单坐标熵项。[精确余项](Run18TailChargeIdentity.lean)为

$$E=\sum_{i\ne j}C(y_i)-\frac{1-e^{-\beta h}}{\rho}
=\frac{x^{1+\beta}-1+(1+\beta)(1-x)}{\rho}.$$

当 $0<\beta\le1$ 时有 $0\le E\le\beta(1-x)^2/\rho$。若 $x>0$，记 $s=(1-x)/\rho$，则[双边界](Run18TailChargeResult.lean)为

$$\frac{1+\beta}2s^2\le\frac E{\beta\rho}\le\frac{1+\beta}{2x}s^2.$$

[标量估计](Run18TailChargeLimit.lean)适用于任何趋零的正尺度。特别地，若 $\beta\to0^+$ 且 $s\to m$，则 $E/(\beta\rho)\to m^2/2$。当所选坐标最大、$M\to m>0$ 且 $\beta\log n\to0$ 时，[变化的有限维数](Run18TailChargePath.lean)也满足该结论。证明允许 $s=0$。

[18 条声明](TailCharge18.tsv) · [公理审计](TailCharge18Audit.lean)。运行 `lake build TailCharge18` 和 `lake env lean TailCharge18Audit.lean`。

## 覆盖所有零坐标面的统一极限

令 $c=(\zeta-1/2)/2>0$。当 $\beta\to0^+$ 时，中心化二元目标 $U(y)$ 在[任意固定区间](Run18TailUniformClosed.lean) $[0,M]$ 上一致收敛到 $cf(y)$。零点附近使用端点估计，其余区间用[中值定理](Run18TailUniformIncrement.lean)控制误差增量。因此对每个固定维数 $d$，在[整个闭盒](Run18TailUniformResult.lean) $[0,M]^d$ 上一致地有

$$\sum_{i=1}^d U(y_i)\longrightarrow c\sum_{i=1}^d f(y_i).$$

同时得到[移动向量的极限](Run18TailUniformPath.lean)。对任意 $\epsilon>0$，当阶数增量充分小时，[加权误差界](Run18TailUniformWeighted.lean)对所有有限维、非负权重和盒中向量同时成立

$$\left|\sum_i w_i U(y_i)-c\sum_i w_i f(y_i)\right|\le \epsilon\sum_i w_i.$$

因此即使维数增长且正总权重变化，[加权平均误差](Run18TailUniformAverage.lean)仍趋零。这一步处理中心化二元目标。转到精确熵约束下的高斯宽度还需合并熵余项与重叠误差。

[13 条声明](TailUniform18.tsv) · [公理审计](TailUniform18Audit.lean)。运行 `lake build TailUniform18` 和 `lake env lean TailUniform18Audit.lean`。

## 零质量处的中心化二元目标

取 $\rho=e^{-K}$，$R=X(K)/(1-e^{-\beta K})$，用二元剖面 $w$ 定义

$$C(y)=(1+\beta)y-\rho^\beta y^{1+\beta},\qquad
U(y)=K^{3/2}\left(\frac{w(\rho y)}{\rho}-R\frac{C(y)}{1+\beta}\right).$$

对 $\beta>0$，在 $0<\rho y<1$ 上，[导数](Run18TailCostDerivative.lean)等于 $T_\beta(-\log y)$。令 $f(y)=y((\log y-1)^2+1)$，$f(0)=0$。[端点比较](Run18TailCostEndpoint.lean)利用柯西中值定理，证明当 $\beta\to0^+$ 时最终有

$$|U(y)|\le \tfrac{\zeta+4}2 f(y)\qquad (0\le y\le e^{-1}).$$

对任何趋零的非负路径 $y$，[目标值都趋于零](Run18TailCostResult.lean)。取 $c=(\zeta-1/2)/2$，在以零为起点的充分短区间内，$U(y)-cf(y)$ 一致地小。

[23 条声明](TailCost18.tsv) · [公理审计](TailCost18Audit.lean)。运行 `lake build TailCost18` 和 `lake env lean TailCost18Audit.lean`。

## 覆盖任意小正质量的统一上界

在临界尺度下，设 $K,D,T_\beta$ 如前。对任何满足 $r\ge0,\ r/K\to0$ 的移动宽度，当阶数增量充分小时，下列不等式同时成立

$$K^{3/2}|D''(t)|\le \zeta+2\quad (t\ge K-r),\qquad
 |T_\beta(h)|\le |h|+\tfrac{\zeta+2}2 h^2\quad(h\ge-r).$$

[曲率证明](Run18TailEnvelopeBand.lean)同时处理左侧移动区间与[右侧整条半轴](Run18TailEnvelopeHalf.lean)。取 $h=-\log y$，[对数界](Run18TailEnvelopeGrowth.lean)覆盖 $0<y\le e^r$，特别地，[小质量区间](Run18TailEnvelopeResult.lean)满足

$$|T_\beta(-\log y)|\le\tfrac{\zeta+4}2(\log y)^2\qquad(0<y\le e^{-1}).$$

常数已经显式给出。这里的阶数门槛仍为定性结论。

[16 条声明](TailEnvelope18.tsv) · [公理审计](TailEnvelope18Audit.lean)。运行 `lake build TailEnvelope18` 和 `lake env lean TailEnvelope18Audit.lean`。

## 移动点处的中心化导数

沿用临界中心 $K$ 与函数 $D$，令 $T_\beta(h)=K^{3/2}D(K+h)$，$c=(\zeta-1/2)/2$。当 $\beta\to0^+$ 时，对任何满足 $h/K\to0$ 的位移，[加权误差](Run18TailTaylorWeighted.lean)满足

$$\frac{T_\beta(h)-c h^2}{1+h^2}\to0.$$

[精确余项](Run18TailTaylorExact.lean)同时适用于正、负及零位移。[移动点公式](Run18TailTaylorRelative.lean)给出趋零的一阶系数及趋于 $c$ 的二阶系数。当 $h=-\log y$，且 $y$ 在正半轴紧区间内任意移动时，[绝对误差](Run18TailTaylorResult.lean)趋零。加权结论允许 $|\log y|=o(K)$，包括趋向零的路径。零端点估计仍需单独论证。

[19 条声明](TailTaylor18.tsv) · [公理审计](TailTaylor18Audit.lean)。运行 `lake build TailTaylor18` 和 `lake env lean TailTaylor18Audit.lean`。

## 临界中心的精确抵消

设 $\zeta>1$ 满足 $e^\zeta=1+2\zeta$。当 $\beta\to0^+$ 时令

$$K=\zeta/\beta-\frac{\log(4\pi\zeta/\beta)-1}{2\zeta-1},\quad
R=\frac{X(K)}{1-e^{-\beta K}},\quad D(k)=X(k)-R(1-e^{-\beta k}).$$

这里 $\Phi(-X(k)/\sqrt2)=e^{-k}$。当 $K,\beta>0$ 时有[精确等式](Run18CenterErrorDefect.lean) $D(K)=0$，又有[放大后的一阶项消失](Run18CenterErrorSlope.lean)和[曲率极限](Run18CenterErrorResult.lean)

$$K^{3/2}D'(K)\to0,\qquad K^{3/2}D''(k)\to\zeta-1/2\quad(k/K\to1).$$

[精确余项恒等式](Run18CenterErrorIdentity.lean)同时保留了指数余项和对数变化项。极限允许任意滤子，包含振荡路径。这一步验证了定理 29 的中心选取。

[21 条声明](CenterError18.tsv) · [公理审计](CenterError18Audit.lean)。运行 `lake build CenterError18` 和 `lake env lean CenterError18Audit.lean`。

## 保留对数常数的高斯分位数展开

对 $k>0$ 令 $\Phi(-X(k)/\sqrt2)=e^{-k}$，记 $s(x)=\varphi(-x/\sqrt2)/(\sqrt2\,\Phi(-x/\sqrt2))$。当 $k\to\infty$ 时，[逆尾函数的极限](Run18QuantileLawResult.lean)为

$$X(k)/\sqrt k\to2,\qquad \sqrt k\,X'(k)\to1,\qquad
(\sqrt k)^3 X''(k)\to-1/2,$$

$$X(k)s(X(k))=2k-\log(4\pi k)+1+o(1).$$

证明使用[精确余项恒等式](Run18QuantileLawIdentity.lean)和负对数分布函数的[反函数求导](Run18QuantileLawSlope.lean)。另证[二元剖面导数](Run18QuantileLawBinary.lean) $w'(p)=X(-\log p)$ 对 $0<p<1$ 成立，并证明[零点连续性](Run18QuantileLawZero.lean)。这些是定理 29 所需的辅助估计。

[35 条声明](QuantileLaw18.tsv) · [公理审计](QuantileLaw18Audit.lean)。运行 `lake build QuantileLaw18` 和 `lake env lean QuantileLaw18Audit.lean`。

## 维数增长时二元误差的统一衰减

以任一最大坐标为参照，记 $D=B-W(p)$，$\rho=e^{-k_0}$。在 $\beta\to0^+$、$M\to m>0$ 下，任取固定非负整数 $q$ 和满足 $2a+r<4/3$ 的实数 $a,r$。对 $n\le e^{a k_0}$ 的全部维数和所有可行分布，[归一化误差](Run18StarDecayUniform.lean)一致满足

$$k_0^q D/\rho^r\longrightarrow0.$$

若 $\beta\log n\to c$，则[充分条件](Run18StarDecayPath.lean)为 $2c/\zeta+r<4/3$。特别地，当 $c<\zeta/6$ 时，[除以临界半径](Run18StarDecayResult.lean)再乘任意固定多项式权重，误差仍趋于零。固定维数可取任意 $r<4/3$。此处未断言等号边界的必要性。

[11 条声明](StarDecay18.tsv) · [公理审计](StarDecay18Audit.lean)。运行 `lake build StarDecay18` 和 `lake env lean StarDecay18Audit.lean`。

## 临界窗口内的一致二元近似

以 $j$ 为参照，记二元和为 $B$，$D=B-W(p)$。若 $0<x\le\Phi(-1)$ 且 $1-p_j\le x$，除 $j$ 外有 $s$ 个正坐标，令 $P=s(s-1)$。则有[六次方界](Run18StarPowerProbability.lean)和[幂次估计](Run18StarPowerHolder.lean)

$$D^6\le 52488\,P^6x^8\log(1/x),\qquad
0\le D\le 7P x^{5/4}.$$

在 $\beta\to0^+$、$M\to m>0$ 的临界窗口内，取 $j$ 为任一最大坐标。[同一个起点](Run18StarPowerWindow.lean)之后，对全部有限维数 $n$ 和可行分布成立

$$D^6\le 52488\,n^{12}(m+1)^8\rho^8 k_0,\qquad
D\le 7n^2(m+1)^{5/4}\rho^{5/4}.$$

[按全部尾坐标求和的版本](Run18StarPowerBinary.lean)包括零质量坐标。定理 29 中的二元近似环节由此通过。二元和的临界展开及向极限目标的过渡仍待核验。

[17 条声明](StarPower18.tsv) · [公理审计](StarPower18Audit.lean)。运行 `lake build StarPower18` 和 `lake env lean StarPower18Audit.lean`。

## 由单个原子概率给出的显式误差界

设 $L>0$ 满足 $p_j\ge\Phi(L/\sqrt2)$，除参照坐标 $j$ 外有 $s$ 个正质量坐标。则[二元近似误差](Run18StarRateResult.lean)满足

$$0\le \sum_{i\ne j,\ p_i>0}\sqrt2\,\varphi(\Phi^{-1}(p_i))-W(p)
\le s(s-1)\,\frac{3}{2e L}e^{-L^2/3}.$$

[参照坐标获胜的概率](Run18StarRatePrice.lean)保证它与每个正质量竞争坐标间的最优价格差至少为 $L$。两项高斯差共用参照坐标，其和的[指数矩](Run18StarRateTriple.lean)为 $e^{3t^2}$。[成对估计](Run18StarRatePair.lean)取 $t=L/3$，直接控制重叠增益的期望。$s\le1$ 时误差为零。

[15 条声明](StarRate18.tsv) · [公理审计](StarRate18Audit.lean)。运行 `lake build StarRate18` 和 `lake env lean StarRate18Audit.lean`。

## 高斯目标与二元问题之和的双侧比较

任取有限分布和正质量参照坐标 $j$。记 $S=\{i\ne j:p_i>0\}$，$B=\sum_{i\in S}\sqrt2\,\varphi(\Phi^{-1}(p_i))$。逐个优化二元价格得到[上界](Run18StarBoundUpper.lean) $W(p)\le B$。

在正支撑面上任选一组最优价格 $c$，令 $a_i=(Z_i-Z_j-c_j+c_i)_+$，则有[误差界](Run18StarBoundResult.lean)

$$0\le B-W(p)\le \mathbb E\sum_{i\in S}\sum_{k\in S\setminus\{i\}}\min(a_i,a_k).$$

这里按有序对求和。[逐点估计](Run18StarBoundOverlap.lean)保留最大增益，以重叠量控制其余增益。单点支撑时两个和都为空。该估计无须熵假设。定理 29 所需的误差衰减率仍须另证。

[15 条声明](StarBound18.tsv) · [公理审计](StarBound18Audit.lean)。运行 `lake build StarBound18` 和 `lake env lean StarBound18Audit.lean`。

## 维数增长时可行尾质量的完整极限区间

在 $\beta\to0^+$、$M\to m>0$ 的临界窗口内，指定一个最大坐标，其余 $N\ge1$ 个坐标合计质量为 $x$。令 $A=\limsup N^{-\beta}$。对最终精确满足熵约束的分布族，沿给定滤子收敛的 $x/\rho$ 的[所有可能极限](Run18TailSpectrumRange.lean)恰好构成

$$\left[\frac{m(1-e^{-\zeta})}{1-A e^{-\zeta}},\,m\right].$$

[构造证明](Run18TailSpectrumResult.lean)实现了区间内每个点，含两个端点。若目标条件幂和低于 $N^{-\beta}$，就[把它提高到这个下界](Run18TailSpectrumClamp.lean)。增长率允许振荡，改取子列后须重新计算 $A$。区间[退化为单点当且仅当 $A=1$](Run18TailSpectrumGrowth.lean)。对所有可行分布一致收敛要求 $N^{-\beta}\to1$。这里已证明可行性，高斯目标的极限过渡仍待核验。

[18 条声明](TailSpectrum18.tsv) · [公理审计](TailSpectrum18Audit.lean)。运行 `lake build TailSpectrum18` 和 `lake env lean TailSpectrum18Audit.lean`。

## 统一保持临界质量的充要条件

删去任一最大坐标，余下 $N\ge1$ 个坐标，合计质量为 $x$。在 $\beta\to0^+$、$M\to m>0$ 的临界窗口内，[下列三条等价](Run18TailCriterionTest.lean)。

* $x/\rho\to m$ 对 $N+1$ 个标签上的所有可行分布及任意最大坐标的选取一致成立。
* 仅检验条件尾分布均匀的单个分布族时，上述收敛成立。
* $\beta\log N\to0$。

对该测试分布，若[增长率](Run18TailCriterionExponent.lean) $\beta\log N\to z\ge0$ 有限，则极限恰为 $m(1-e^{-\zeta})/(1-e^{-z}e^{-\zeta})$，当 $z>0$ 时[严格低于 $m$](Run18TailCriterionResult.lean)。若增长率趋于正无穷，极限为 $m(1-e^{-\zeta})$。本结果不要求分布最优。

新增 6 个模块、[15 条声明](TailCriterion18.tsv)及[审计入口](TailCriterion18Audit.lean)。

## 维数任意增长时的条件熵判据

取临界尺度 $\beta\to0^+$、$M\to m>0$。删去一个指定的最大坐标，记剩余总质量为 $x$，将余下坐标归一化得到 $q$。允许标签数任意变化。对每个有限 $z\ge0$，[下列极限等价](Run18TailMomentMarked.lean)

$$\beta H_{1+\beta}(q)\to z \quad\Longleftrightarrow\quad
\frac{x}{\rho}\to\frac{m(1-e^{-\zeta})}{1-e^{-z}e^{-\zeta}}.$$

特别地，$x/\rho\to m$ 当且仅当缩放条件熵趋零。[幂和形式](Run18TailMomentEquivalence.lean)还包括条件幂和趋零的端点，此时极限质量为 $m(1-e^{-\zeta})$。证明利用[两侧标量不等式](Run18TailMomentBounds.lean)，并能从正的极限质量[反推条件幂和](Run18TailMomentRecover.lean)。结论适用于临界窗口的所有可行分布。

新增 9 个模块、[22 条声明](TailMoment18.tsv)及[审计入口](TailMoment18Audit.lean)。

## 临界尾部单纯形的精确恢复

设 $\alpha>1$ 且 $0<h<\log 2$。给定任意条件概率向量 $q$，存在[唯一质量](Run18RecoverTailUnique.lean) $x\in(0,1/2)$，使 $(1-x,xq)$ 的 Rényi 熵等于 $h$。该参数化与首坐标最大的熵约束分布[一一对应](Run18RecoverTailChart.lean)，允许 $q$ 含零坐标。

在固定尾部维数 $d$、$\beta\to0^+$、$M\to m>0$ 时，删去最大首坐标并除以 $\rho$ 后的[全部可达极限](Run18RecoverTailResult.lean)恰为总质量为 $m$ 的非负向量。[恢复构造](Run18RecoverTailLift.lean)取 $q=y/m$，最终每个参数都精确满足熵约束。这证明了定理 29 的可行集恢复部分，高斯目标估计与有限阶最优解性质仍待证明。

新增 10 个模块、[25 条声明](RecoverTail18.tsv)及[审计入口](RecoverTail18Audit.lean)。

## 允许维数增长的尾部总质量一致极限

从 $n$ 个标签的概率向量中删去任一最大坐标，记 $s=1-p_j$，阶数为 $1+\beta>1$ 的 Rényi 熵为 $h$，$\delta=1-e^{-\beta h}$。[在 $\rho/n$ 处取切线](Run18TailMassRadius.lean)，并[用熵控制每个尾部坐标](Run18TailMassNormalize.lean)，在半径与两分母均为正时得到

$$\frac{\delta/\rho-\beta(\rho/n)^\beta}{1+\beta-(\rho/n)^\beta}\le\frac{s}{\rho}\le\frac{\delta/\rho}{1-h^\beta}.$$

对定理 29 的临界半径，若 $\beta\to0^+$、$M\to m>0$ 且 $\beta\log n\to0$，则 $s/\rho$ 在所有可行分布上[一致趋于 $m$](Run18TailMassUniform.lean)。维数可以增长，允许坐标为零。固定维数下，[缩放尾部存在收敛子列](Run18TailMassResult.lean)，任意极限点非负且总质量恰为 $m$。这些结论描述可行集，高斯目标的极值传递仍需进一步估计。

新增 12 个模块、[30 条声明](TailMass18.tsv)及[审计入口](TailMass18Audit.lean)。

## 临界窗口的熵尺度

采用定理 29 的[中心与半径](Run18CenterLawBase.lean)，令 $\rho=e^{-k_0}$、$D=1+\beta-\rho^\beta$、$M=(1-e^{-\beta h})/(D\rho)$。沿任意满足 $\beta\to0^+$ 的滤子，对 $m>0$ 有[双向等价](Run18CenterLawConverse.lean)

$$M\to m\quad\Longleftrightarrow\quad \beta h/\rho\to m(1-e^{-\zeta}).$$

[对数中心化](Run18CenterLawLog.lean)给出 $\log(1/h)-k_0-\log\beta\to-\log(m(1-e^{-\zeta}))$。由此推出[熵从正侧趋零](Run18CenterLawEntropy.lean)及 $h^\beta\to e^{-\zeta}$，无需另设熵为正或熵趋零。[显式反函数](Run18CenterLawInvert.lean)对任意趋于正有限值的质量路径给出最终唯一的熵参数。本批只处理归一化部分。

新增 9 个模块、[29 条声明](CenterLaw18.tsv)及[审计入口](CenterLaw18Audit.lean)。

## 临界极限问题的全部极大解

设尾部维数 $d=c+1\ge2$、总质量 $m>0$。[极大解的充要条件](Run18LimitPeakResult.lean)由唯一临界质量 $\theta(c)$ 决定。常数向量恰在 $m\le\theta(c)$ 时最优。若 $m\ge\theta(c)$，还要取 $(t,1/t,\ldots,1/t)$ 的全部排列，其中 $t=(m+\sqrt{m^2-4c})/2$。

[带标签解数](Run18LimitPeakCount.lean)在临界值下方为 1、上方为 $d$。临界点处若 $d>2$ 则有 $d+1$ 个解，若 $d=2$ 则[两个形状重合](Run18LimitPeakSize.lean)，仅有 1 个解。最大值由最优向量的目标值给出。这些结论针对定理 29 的极限单纯形，高斯收敛和有限阶转变仍需独立证明。

新增 9 个模块、[24 条声明](LimitPeak18.tsv)及[审计入口](LimitPeak18Audit.lean)。

## 极限极大值的唯一临界质量

对实数 $c\ge1$，记 $M=t+c/t$、$A=M/(c+1)$、$D=f(t)+cf(1/t)-(c+1)f(A)$，其中 $y>0$ 时 $f(y)=y((\log y-1)^2+1)$。[导数](Run18SplitGainDerivative.lean)为 $(1-c/t^2)(\log^2 t-\log^2 A)$，第二因子在 $t>1$ 时恒正。因此在 $t\ge1$ 上，$D$ [先降后升](Run18SplitGainTurn.lean)，转折点为 $\sqrt c$。

当 $m\ge2\sqrt c$ 且取大根 $t=(m+\sqrt{m^2-4c})/2$ 时，[唯一零点](Run18SplitGainResult.lean)为 $m=\theta(c)$，且 $D$ 与 $m-\theta(c)$ 同号。[临界质量的界](Run18SplitGainSign.lean)为 $\theta(1)=2$，$c>1$ 时有 $2\sqrt c<\theta(c)<c+1$。该比较针对定理 29 的极限目标。

新增 10 个模块、[28 条声明](SplitGain18.tsv)及[审计入口](SplitGain18Audit.lean)。

## 临界极限问题的全部极小解

在维数 $d\ge1$、总质量 $m>0$ 的非负单纯形上，令 $r$ 为[相邻比较](Run18RungResult.lean)确定的首个最优支撑数。[全体极小解](Run18FillResult.lean)包含任意选 $r$ 个坐标置为 $m/r$、其余置零的向量。当且仅当 $r<d$ 且 $m=e\sqrt{r(r+1)}$ 时，另加入支撑数为 $r+1$ 的同类向量。

[带标签的解数与最小值](Run18FillCount.lean)分别为 $\binom dr$（并列时再加 $\binom d{r+1}$）与 $m((\log(m/r)-1)^2+1)$。这些公式对应定理 29 的极限目标，高斯问题向该目标的收敛仍需独立证明。

新增 9 个模块、[24 条声明](Fill18.tsv)及[审计入口](Fill18Audit.lean)。

## 极限单纯形上的两坐标变分

令 $f(y)=y((\log y-1)^2+1)$ 且 $f(0)=0$。在 $y_i\ge0$、$\sum_i y_i=m$ 下考察 $\sum_i f(y_i)$ 的极值。按大小排列两个变化的坐标后，[变分导数](Run18ShiftPairDerivative.lean)的符号由两坐标之积决定。

* [任意极小向量](Run18ShiftPairFace.lean)在正支撑上等质量。若两个正坐标不等，合并或平均其中一种操作必严格降低目标。
* [任意非常数极大向量](Run18ShiftPairLargest.lean)恰有一个坐标为 $t>1$，其余均为 $1/t$。[原点连续性](Run18ShiftPairContinuity.lean)允许从零坐标出发进行变分。

这里给出定理 29 极限目标的必要形状。候选比较与从高斯宽度转移到极限问题还需分别处理。

新增 9 个模块、[22 条声明](ShiftPair18.tsv)及[审计入口](ShiftPair18Audit.lean)。

## 定理 29 的极限极小值比较

删除最大质量后，设可用标签数为 $d$，极限总质量为 $m>0$。在 $1\le r\le d$ 中最小化 $(\log(m/r)-1)^2$。[获胜的最小整数](Run18RungFirst.lean)为

$$r_0=\min\left(d,\left\lceil\frac{\sqrt{1+4(m/e)^2}-1}{2}\right\rceil\right).$$

当且仅当 $r_0<d$ 且 $m=e\sqrt{r_0(r_0+1)}$ 时，[另有一个获胜整数](Run18RungResult.lean) $r_0+1$。每个这样的并列点都出现，不存在三重并列，所有获胜整数随 $m$ 增大而有序。这里证明了极限问题中的整数比较，从有限阶高斯问题向极限问题的过渡仍需单独证明。

新增 8 个模块、[21 条声明](Rung18.tsv)及[审计入口](Rung18Audit.lean)。

## 命题 28 与临界值两侧的极值

[Selection.proposition28](Run18HorizonResult.lean) 合并了下文的有限充分判据和临界值以下的渐近结论。固定 $n\ge3$，设 $\beta\to0^+$，最终 $h>0$ 且 $\beta\log(1/h)\to z>0$。以 $\zeta$ 表示 $e^\zeta=1+2\zeta$ 的[唯一正根](Run18HorizonRoot.lean)。证明适用于一般滤子，也适用于任意序列。

* 若 $z<\zeta$，[最终](Run18HorizonLimit.lean)所有极大分布的重数均为 $(1,1,n-2)$，极小分布在置换意义下唯一，为满支撑分布 $Q$。
* 若 $z>\zeta$，[最终](Run18HorizonLarge.lean)极大分布为 $Q$，极小分布为二点分布 $P$，各自在置换意义下唯一。极大值的两种最小停止层数均为 1。

乘以 $\beta$ 后，[对数比区间的两个端点](Run18HorizonEnds.lean)均趋于 $z$，[相对误差](Run18HorizonError.lean)趋于零。等号情形 $z=\zeta$ 需要更细的尺度。整稿形式化仍在进行。

新增 11 个模块、[22 条声明](Horizon18.tsv)及[审计入口](Horizon18Audit.lean)。

## 同时确定极大和极小分布的有限判据

取 $n\ge3$、$\alpha=1+\beta>1$、$0<h<\log 2$，沿用下文的 $K,U,E$。当 $K\ge10$ 且 $E\le1/10$ 时，[命题 28 的有限部分](Run18SpreadResult.lean)可将原稿条件 $\beta U\le1/2$ 放宽为 $\beta U\le2/3$。每个极大分布的正质量重数均为 $(1,1,n-2)$。[全部极小分布](Run18SpreadMinimum.lean)恰为一个满支撑分布的 $n$ 个排列，其中一个质量较大，其余 $n-1$ 个质量相等。

更一般的充分条件为 $\beta\le1/37$ 且 $\alpha(1+2E)G(\beta U)<2(1-E)$。[价格间隙必要条件](Run18ExchangeRateResult.lean)把两个尾部总质量之比控制在 2 以内，进而[控制对数比的变化](Run18SpreadRatio.lean)，在两值归约后[排除全部更小支撑](Run18SpreadExclude.lean)。[常数估计](Run18SpreadConstant.lean)包含 $G(2/3)<10/7$，无需数值搜根。

新增 10 个模块、[19 条声明](Spread18.tsv)及[审计入口](Spread18Audit.lean)。

## 由相对误差估计确定极大分布的三种质量

取 $n\ge3$、$\alpha>1$、$0<h<\log 2$，以 $K,U$ 记下文给出的对数比上下界。令

$$E=n\log(\sqrt{2\pi}(1+2\sqrt K))/K.$$

当 $K\ge10$ 时，最大质量与次大质量对应的[价格差平方](Run18RegimeGap.lean)至少是两者对数比的 $4(1-E)$ 倍。误差估计保留实际对数比，在[下端点以上一致成立](Run18RegimeScale.lean)。因此当 $G((\alpha-1)U)<2(1-E)$，其中 $G(t)=(e^t-1)/t$，则[所有极大分布](Run18RegimeMax.lean)均具有三种正质量，重数依次为 $(1,1,n-2)$。这里未断言极大轨道唯一。

新增 7 个模块、[12 条声明](Regime18.tsv)及[审计入口](Regime18Audit.lean)。

## 固定熵下增加支撑的必要条件

取 $\alpha>1$。两个等熵分布各有一个较大质量，其余正质量分别有 $m$ 个和 $l>m\ge1$ 个，各自相等。记两者尾部总质量为 $r,u$，第二个分布的最大质量与单个尾部质量之比的对数为 $w$。设 $C=\alpha(\exp((\alpha-1)w)-1)/(\alpha-1)$。由[有限步熵比较](Run18ExchangeRateLaw.lean)可得

$$r>u,\qquad r\log(l/m)\le C(r-u).$$

在有序标签对的条件下，若第一个分布使宽度最小，其正价格间隙 $x$ [必须满足](Run18ExchangeRateResult.lean)

$$x^2+2\log(l/m)\le 2C.$$

这一必要条件来自熵比较和较大支撑上的试探价格。

新增 8 个模块、[13 条声明](ExchangeRate18.tsv)及[审计入口](ExchangeRate18Audit.lean)。

## 不同支撑上的宽度比较

设 $p$ 的定价解在标签 $i$ 处为零，其余 $m\ge1$ 个正质量标签的价格均为 $-x$，其中 $x>0$。在另一个具有 $1+l$ 个正质量标签的分布 $q$ 上任选一个正坐标 $q_j$，且 $l>m$。若

$$\left(1+\frac{2\log(l/m)}{x^2}\right)(1-q_j)<1-p_i,$$

则 [高斯宽度严格减小](Run18OfferWidth.lean)。$q$ 的其余正坐标允许互不相等。对分布函数之差积分可得[两个支撑面上的代价差](Run18OfferDiff.lean)，再由试探价格和离散积分比较导出[固定熵下的排除检验](Run18OfferExclude.lean)。这是命题 28 的中间步骤。

新增 9 个模块、[12 条声明](Offer18.tsv)及[审计入口](Offer18Audit.lean)。

## 不同整数重数下的高斯积分比较

设 $\Phi$ 为标准正态分布函数，定义

$$V_m(x)=\int_{\mathbb R}\Phi(t)(1-\Phi(t+x)^m)\,dt.$$

对任意整数 $1\le m<l$ 和 $x>0$，[离散比较定理](Run18DilationResult.lean)给出

$$y\ge x+\frac{2\log(l/m)}{x}\quad\Longrightarrow\quad V_l(y)\le V_m(x).$$

用对数凹性和[支撑直线](Run18DilationLine.lean)把被积函数差控制在两个带权二元尾项之差内。将变量[平移](Run18DilationShift.lean) $d=\log(l/m)/x$，权重减小，两个分布函数相乘得到因子 $\exp(-xd)=m/l$。全实轴可积性由[高斯上界](Run18DilationDecay.lean)保证。这一步用于命题 28，无需对标签数求导。

新增 10 个模块、[20 条声明](Dilation18.tsv)及[审计入口](Dilation18Audit.lean)。

## 定理 27 与带标签解的精确计数

[Selection.theorem27](Run18LowEndsResult.lean) 在 $n\ge3$、$\alpha>1$、$0<h<\log2$ 时合并两条充分条件。沿用下文的 $K,U,\beta,G$。若

$$G(\beta K)>2+\frac{2(2+\sqrt{2\log(n-1)})}{\sqrt K},$$

则[极大分布](Run18LowEndsMaximum.lean)恰为一大其余相等的满支撑分布的 $n$ 个排列，两种最小停止层数均为 1。[极小分布](Run18LowEndsMinimum.lean)恰为把两个不同的正质量放到两个不同标签上的 $n(n-1)$ 个排列。两端都只有一个置换轨道。

若
$$G(\beta U)<2-\frac{2\log((n-1)\sqrt{2\pi}(1+\sqrt{2U}))}{K},$$
则所有极大分布均有[三种正质量](Run18LowEndsMax.lean)，重数为 $(1,1,n-2)$。此处未断言三值极大轨道唯一，也未用严格判据处理取等边界。

新增 10 个模块、[17 条声明](LowEnds18.tsv)及[审计入口](LowEnds18Audit.lean)。整稿形式化和全量空目录重建仍在进行。

## 从熵输入到严格的分裂符号

设 $n\ge3$，$\alpha>1$，$0<h<\log 2$，$\beta=\alpha-1$。[最大与次大质量](Run18BandTestChoose.lean)的对数比落在 $[K,U]$ 内，其中

$$K=-\log(e^h-1),\qquad U=\log\frac{n-1}{1-\exp(-\beta h/\alpha)}.$$

记 $G(z)=(e^z-1)/z$。[两条判据](Run18BandTestTests.lean)分别比较 $G(\beta K)$ 与分数上界、$G(\beta U)$ 与分数下界。[联合结论](Run18BandTestJoint.lean)中，第一条判据使每个驻点分布恰有两种正质量，且极小分布的次大质量只出现一次。第二条判据使极大分布的次大质量只出现一次。证明使用了此前通过验证的接触点积分证书。

新增 9 个模块、[16 条声明](BandTest18.tsv)及[审计入口](BandTest18Audit.lean)。

## 定理 27 的双侧分数界

给定 $n\ge3$，记 $i$ 为唯一最大质量标签，$j$ 为任一正质量次大标签。设 $k=\log(p_i/p_j)$，$x=v_i-v_j$，$m=M(-v_j)$。对满足驻点价格方程的分布，任取 $0<K\le k\le U$ 都有[双侧界](Run18LowBandInterval.lean)

$$2-\frac{2\log((n-1)\sqrt{2\pi}(1+\sqrt{2U}))}{K}
\le \frac{xm}{k}\le
2+\frac{2(2+\sqrt{2\log(n-1)})}{\sqrt K}.$$

证明允许其余标签质量为零。先用其余标签总质量控制[二元胜出概率](Run18LowBandPair.lean)，再将[指数函数的仿射下界](Run18LowBandLine.lean)按真实胜出密度积分，直接得到[分数上界](Run18LowBandScore.lean)。这一批给出解析估计，极值分类所需的符号比较另行处理。

相关模型可参见 Peter Cotton 的[多项 Probit 校准论文](https://github.com/microprediction/winning/blob/02940dad112ce39fbc6ab66d372f82bc035aac9a/papers/factor-probit-transform/scalable-share-calibration.tex)。此处估计的是驻点分布的特定对数分数。新增 11 个模块、[24 条声明](LowBand18.tsv)及[审计入口](LowBand18Audit.lean)。

## 命题 34 及熵区间交界点

[Selection.proposition34](Run18FaceLimitTotal.lean) 合并了极值形状、极限质量与偏移的唯一性，以及任意选取的极大分布族的衰减率。固定 $2\le k<n$，当 $h=\log k$ 时，第一偏移差和两项质量的对数差同时趋于零。记 $m_k$ 为均匀分布的高斯分数，末组质量为 $z_\alpha$。此时

$$\lim_{\alpha\downarrow1}(\alpha-1)^2\log z_\alpha=-\frac{k}{2(k+1)m_k^2}.$$

证明先用[控制收敛](Run18FaceLimitValue.lean)得到固定点极限，再用[凹性](Run18FaceLimitShape.lean)从左右夹住[移动割线](Run18FaceLimitSlope.lean)。没有假设导数在积分号下收敛。结论逐个固定维数和熵值成立，三值时不主张极大轨道唯一。

新增 8 个模块、[14 条声明](FaceLimit18.tsv)及[审计入口](FaceLimit18Audit.lean)。下文保留各阶段的历史记录。全稿形式化和全量空目录重建仍在进行。

## 开熵区间内的精确衰减率

固定 $2\le k<n$，取 $\log(k-1)<h<\log k$。记 Shannon 极限质量为 $a=(1-u)/(k-1)$ 和 $0<u<1/k$，$D>0$ 由 $\int\varphi(t)\Phi(t-D)^{k-1}\,dt=u$ 唯一确定。对任取极大分布的末组质量 $z_\alpha$，[精确极限](Run18ThresholdInterior.lean)为

$$\lim_{\alpha\downarrow1}(\alpha-1)^2\log z_\alpha=-\frac{k}{2(k+1)}\left(\frac{D}{\log(a/u)}\right)^2.$$

[偏移差收敛](Run18ThresholdGaps.lean)与[乘子估计](Run18ThresholdMultiplier.lean)消去了上一批尺度转换的收敛前提，允许极大分布随阶数任意选取。$h=\log k$ 时的衰减率还需单独计算割线极限。

新增 11 个模块、[26 条声明](ThresholdMass18.tsv)及[审计入口](ThresholdMass18Audit.lean)。

## 三组高斯偏移下的尾部获胜概率

设 $k=j+1$。前 $j$ 个偏移为零，一个为 $-d$，末组 $m$ 个偏移为 $-x$。记末组单个标签的获胜概率为 $V$。[高斯指数估计](Run18WinningUpper.lean)和[阈值事件](Run18WinningLower.lean)给出[双侧界](Run18WinningCost.lean)。当 $x$ 趋于无穷且非负的 $d$ 收敛到有限值时，$-\log V/x^2$ [趋于](Run18WinningLimit.lean) $k/(2(k+1))$。

[极大分布满足价格方程](Run18WinningSystem.lean)。[命题 34 的尺度转换](Run18WinningTransfer.lean)以 $d$ 收敛、$\beta T\to c>0$ 为前提，其中 $T$ 是乘子。由此得到 $t_\beta^\beta\to0$、$\beta x\to c$ 和 $\beta^2\log t_\beta\to-kc^2/(2(k+1))$。这两条收敛前提须另证。

新增 14 个模块、[31 条声明](WinningRate18.tsv)及[审计入口](WinningRate18Audit.lean)。

## 一阶附近的质量收敛

[统一误差界](Run18ContinuityUniform.lean)为 $0\le H_1(p)-H_\alpha(p)\le n(\alpha-1)$，适用于随 $\alpha>1$ 变化的任意 $n$ 维概率向量，包括零坐标。固定分布时一阶处的双侧极限已有相关 [Lean 证明](https://github.com/JD-Jones-ASES/renyi-monotonicity/blob/f990878ac03c85b08e80f8b169cbec5941d34e6a/RenyiMonotonicity/EntropyOrder.lean#L149)。

[命题 34 的质量极限](Run18ContinuityLeading.lean)覆盖固定 $2\le k<n$、$\log(k-1)<h\le\log k$ 和任意极大分布的选取。阶数从右趋于 1 时，三组质量的重数最终为 $k-1,1,n-k$，极限为 $((1-u)/(k-1),u,0)$。其中 $u$ 由 [Shannon 方程](Run18ContinuityRoot.lean)唯一确定，允许 $u=1/k$。极小分布最终为一大其余相等。[最后一个熵区间](Run18ContinuityBands.lean)的两端各有 $n$ 个带标签解。

尾部概率的精确对数衰减率尚需单独证明。新增 12 个模块、[31 条声明](LeadingMass18.tsv)及[审计入口](LeadingMass18Audit.lean)。

## 推论 16 与 Shannon 小熵渐近式

[合并声明](Run18ShannonTotal.lean)覆盖一般可加熵的全区间比较、低熵二点公式和 Shannon 小熵渐近。对于 $D\ge0$，联合优化模型和选择规则所得的尖锐值等于独立标准正态最优值乘 $D/\sqrt2$。[零直径时](Run18ShannonZero.lean)任意指定分布的最优值均为零。

对 $n\ge2$、$D>0$ 和 Shannon 熵，[最优值与 $D\sqrt2\,h/\sqrt{\log(1/h)}$ 的比值趋于 1](Run18ShannonLimit.lean)。取 $u=\Phi(-x)$，用[二点熵余项](Run18ShannonEntropy.lean)和[高斯尾部估计](Run18ShannonGrowth.lean)证明极限，再由[熵参数反演](Run18ShannonInverse.lean)得到 $h\downarrow0$ 的结论。模型与定理 17 相同。定理 15 的一般噪声分类仍待完成。

新增 11 个模块、[34 条声明](EntropyLimit18.tsv)及[审计入口](EntropyLimit18Audit.lean)。

## 一般可加熵约束下的高斯选择

令 $S(p)=\sum_i\psi(p_i)$、$H_k=k\psi(1/k)$。[对熵函数的假设](Run18TraceBase.lean)包括两端为零、连续、内部二阶导数为负、$-x\psi''(x)$ 不增。

[全区间比较](Run18TraceAll.lean)证明每个 $0\le h\le H_n$ 都能达到，联合优化的高斯选择最大值等于独立标准正态最大值乘 $D/\sqrt2$。对 $n\ge2$、$D>0$ 和 $0<h<H_2$，[二点公式](Run18TraceLow.lean)给出等式约束和预算约束的共同尖锐值 $D\varphi(\Phi^{-1}(u))$，其中 $0<u<1/2$ 是 $\psi(u)+\psi(1-u)=h$ 的唯一解。[幂和比较](Run18TracePower.lean)对所有 $a>1$ 成立。[Shannon 特例](Run18TraceSharp.lean)给出 $H_2=\log2$。小熵渐近式、一般噪声下的形状分类分别核验。

新增 12 个模块、[27 条声明](TraceChoice18.tsv)及[审计入口](TraceChoice18Audit.lean)。

## 由接近一阶的幂和约束得到尖锐界

取 $n\ge2$、$0<u<1/2$。若每个 $1<a\le 1+1/(400(1+\log n))$ 都有 $\sum_i p_i^a\ge u^a+(1-u)^a$，则[独立高斯宽度的最大值](Run18QuotaValue.lean)为 $\sqrt2\,\varphi(\Phi^{-1}(u))$，二点分布可取等。这里明确要求一段阶数上的约束。

[最大原子下界](Run18QuotaHead.lean)与[两标签近似](Run18QuotaApprox.lean)给出证明。每次给出容许误差，只需选用一个足够接近 1 的阶数，然后用单纯形上宽度的一致连续性。一般熵约束推出这些幂和条件的证明另列。新增 11 个模块、[24 条声明](BinaryQuota18.tsv)及[审计入口](BinaryQuota18Audit.lean)。

## 定理 17 与增量直径约束下的高斯选择

[统一声明](Run18OrdersTotal.lean)把[独立情形](Run18OrdersStatement.lean)与一般高斯选择放在一个定理内。前者包括极大值的满支撑、分界及两侧的形状、每一维全部熵水平的精确相变、临界阶数的极限常数、固定正熵的极大值展开。两个熵端点单独处理。在[允许相关的模型](Run18OrdersGaussian.lean)中，严格高于相变阈值时，每个内部熵仍恰有 $n$ 个最优概率向量。

以任意有限个独立标准正态变量的线性像定义中心高斯向量，允许退化，也允许选择规则使用额外随机性。[二阶矩](Run18BridgeMoment.lean)在原样本空间中严格等于行间距离的平方。对任意给定概率向量 $p$，若 $D>0$ 且 $\mathbb E(G_i-G_j)^2\le D^2$ 对每一对坐标成立，则在全部允许的观测模型和选择规则中，[最大收益](Run18BridgeSharp.lean)为 $DW(p)/\sqrt{2}$。缩放后的独立模型取等，概率为零的标签也在范围内。单个固定模型未必取等。

[一般分布约束](Run18BridgeOpt.lean)和[定理 17 的 Rényi 情形](Run18BridgeRenyi.lean)给出最优选择概率向量集合的双向等价。[最优分布清单](Run18BridgeRoster.lean)保留精确解数、首次完整层及永久完整层，以精确实数比较为基础。这里的计数对象是概率向量。

给定质量问题与[张永贤的协方差不等式](https://github.com/mxym/math/blob/f4c80083b8d2bb31f4c211247f1ac3d06ce2c492/research/gaussian-prescribed-mass-centroid-ellipsoid/paper.md#L237)相关，另见其 [Lean 核验范围](https://github.com/mxym/math/blob/f4c80083b8d2bb31f4c211247f1ac3d06ce2c492/research/gaussian-prescribed-mass-centroid-ellipsoid/formal/README.md)。本仓库用带偏移的高斯比较直接证明，不主张给定质量不等式的首创性。新增 16 个模块、[38 条声明](GaussianChoice18.tsv)及[审计入口](GaussianChoice18Audit.lean)。

## 带任意固定偏移量的高斯最大值比较

[有限维 Sudakov–Fernique 不等式](Run18TurnMax.lean)允许两个矩阵列数不同、协方差奇异。若 $\|A_i-A_j\|^2\le\|B_i-B_j\|^2$ 对所有行对成立，则给两组得分各加同一个向量 $d$ 后，第一组的期望最大值不超过第二组。沿圆弧插值[在积分号下求导](Run18TurnUnder.lean)，分别对两组独立正态坐标分部积分，得到[导数符号](Run18TurnSign.lean)。[平滑逼近](Run18TurnSandwich.lean)的误差上界为 $\log(n)/k$。

已有相关 Lean 实现包括[中心高斯协方差形式](https://github.com/RemyDegenne/Maiti2026Power/blob/e1d921f9ac6d3fc66bdbdfc93fd2d5fab2825faa/Maiti2026Power/ForLMLExplore/Probability/SudakovFernique.lean#L274)、[平移不变次模函数比较](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/lean/OAI/NumberTheory/Langlands/GaussianRows/Compare.lean#L251)和[对数配分函数比较](https://github.com/pmaronow/slowequilibration-palomar/blob/a28aaa336343c4caf43791ababd8ed0ee5c7b58e/SlowEquilibration/GaussianIncrementComparison.lean#L55)。这里独立证明带偏移向量的形式，用于处理指定选择概率的对偶问题。新增 12 个模块、[27 条声明](GaussianMax18.tsv)及[审计入口](GaussianMax18Audit.lean)。

## 高斯分部积分与成对增量

[坐标分部积分公式](Run18SteinIdentity.lean)只需规定单个坐标方向上的导数。令 $Z$ 为标准高斯向量，$p_i$ 为 $cAZ+d$ 的指数归一化权重。[加权积分恒等式](Run18GibbsMaster.lean)和[成对增量公式](Run18GibbsEnergy.lean)将 $\mathbb E\sum_i p_i(AZ)_i$ 化为 $\frac c2\mathbb E\sum_{i,j}p_ip_j\|A_i-A_j\|^2$。此处允许矩形系数矩阵。相关工作包括 [Stein 公式的其他 Lean 表述](https://github.com/fxeqxmulfx/transformer/blob/4f85620da7c268eb7067aeb46bee4c6159e6eb66/src/Transformer/Homogenized/Section7_StandardGaussianPolynomialStein.lean#L93)与[高斯插值导数](https://github.com/fxeqxmulfx/transformer/blob/4f85620da7c268eb7067aeb46bee4c6159e6eb66/src/Transformer/Homogenized/GaussianInterp.lean#L101)。新增 12 个模块、[39 条声明](GaussianStein18.tsv)及[审计入口](GaussianStein18Audit.lean)。相关高斯比较的端点不等式另列。

## 极大值临界阶数的精确极限

令 $K_n=\sqrt{2\log n}$，$\tau_n$ 为单大质量分布在所有熵水平同时最优的临界阶数。[极限定理](Run18CrownLimit.lean)给出
$$\lim_{n\to\infty} K_n(\tau_n-1)=1/(\sqrt\pi\log2).$$

下界来自[二元比较](Run18ScanBelow.lean)。对任意 $L>1/(\sqrt\pi\log2)$，取 $k=K_{n-1}$、$a=1+L/k$、$D=L/2$，在 $t=\sqrt{2\log k}$ 处[验证有限维判据](Run18CrownActivate.lean)，得到匹配的上界。[临界值两侧](Run18CrownPhase.lean)分别得到严格失效参数集正长度，或所有内点熵层恰有 $n$ 个带标签极大值且两种最早停止层均为 1。此处完成定理 17 的临界阶数极限，相关高斯向量比较另列。新增 7 个模块、[15 条声明](MaximumLimit18.tsv)及[审计入口](MaximumLimit18Audit.lean)。

## 主组质量的显式下界和极大值的有限维判据

取 $\beta=a-1>0$、$0<D\le\beta(K_n-1-3/\sqrt\beta)$ 和 $R=2+9/(2D^2)+\log(1+1/D)$。若内点熵水平下的极大值分布偏离单大质量形状，则[每个超过最小质量的标签](Run18BulkUpper.lean)都具有严格大于 $e^{-R}$ 的质量，且这样的标签至少有两个。证明包括[最大质量并列](Run18BulkShape.lean)的情形。阶数至多为 2 时，[分解与尾部上界](Run18BulkExtract.lean)给出的补集项至多为 $n^{-\beta}e^R$。由此得到[仅含标量的充分条件](Run18BulkFinite.lean)，其假设中没有分布和熵水平。新增 11 个模块、[20 条声明](MaximumMass18.tsv)及[审计入口](MaximumMass18Audit.lean)。

## 极大值的分组排除判据

将一个内点熵水平的极大值分布写成支撑互不相交的两组 $bp+(1-b)q$。主组 $p$ 的正质量满足 $-\log p_i\le R$。令 $k=\sqrt{2\log(n-1)}$、$T=(1-b)^a\sum_i q_i^a/(ab^{a-1})$。[有限维必要条件](Run18GroupScreen.lean)结合[截断误差](Run18GroupRemove.lean)，得到[一致排除定理](Run18GroupUniform.lean)。若 $k\to\infty$、$a\to1$、$(a-1)k\to L>\lambda_*$、$(a-1)R\to0$ 且 $kT\to0$，则 $bH_1(p)\to0$，主组不能同时含两个质量有统一正下界的标签。此处允许熵水平和两组标签随维数变化，主组与尾组的尺度条件仍需验证。新增 14 个模块、[30 条声明](GroupTest18.tsv)及[审计入口](GroupTest18Audit.lean)。

## 极大值临界阶数的积分式与缩放界

在内部单大质量路径 $q(z)$ 上，取本身宽度严格小于同熵最优值的参数集 $F_n(a)$。若某一点失败，则在整个小区间上都失败。[门槛积分式](Run18ScanTau.lean)给出 $\tau_n=1+\int_1^2{\bf1}\{|F_n(a)|>0\}\,da$，其中内层长度也由积分给出。

令 $K_n=\sqrt{2\log n}$，这里用 $b_n$ 表示 $\tau_n-1$。由[临界阶数的必要条件](Run18ScanPoint.lean)和[充分维数估计的反推](Run18ScanNecessary.lean)，对任意 $L<1/(\sqrt\pi\log 2)$、$U>\sqrt\pi/2$，[严格双边界](Run18ScanBand.lean) $L<K_nb_n<U$ 在充分大维数均成立。两端的极限常数仍有差距。新增 10 个模块、[26 条声明](MaximumScale18.tsv)及[审计入口](MaximumScale18Audit.lean)。

## 各维数下极大值的全熵门槛

对 $n\ge3$，[定理 17 的阶数部分](Run18RayLimit.lean)给出 $\tau_n>1$，一个大质量和 $n-1$ 个等小质量组成的 $Q$ 在全部内部熵水平最优，当且仅当 $\alpha\ge\tau_n$。在[严格高于门槛](Run18RayExact.lean)时，所有极大解都是它的排列，标号解恰有 $n$ 个，首次和永久停止层均为 1。临界阶数处保留并列的可能。

[正下界](Run18RayLower.lean)使用任意一个固定的 $Q$。在两种质量为 $x>y$、对应偏移量之差为 $g$、小质量偏移量为 $v$ 时，令 $L=\log(x/y)$、$D=gJ'(v)/y$，则 $D>L$ 且 $\tau_n-1\ge(D-L)/(DL)$。[维数界](Run18RayBounds.lean)给出 $\tau_3=2-4/(3\sqrt3)$，$n\ge4$ 时 $\tau_n\le1.23$。还证明了 $\tau_n\to1$。以 $K_n$ 缩放后的极限常数仍待核验。新增 11 个模块、[33 条声明](MaximumRay18.tsv)及[审计入口](MaximumRay18Audit.lean)。

## 用面积计算统一支撑下降门槛

连续曲线 $f$ 上，取 $0\le x<y\le W$、$f(y)<t$、$f(y)\le f(x)$ 的点对面积 $A_f(t)$。[正面积判据](Run18ValleyExact.lean)与存在一对这样的点等价。两个高度相等时，中间或者整段为常值，或者能找到严格下降的点对。

在 $n+1$ 维，把所有支撑曲线的上述面积都为零的阶数在 $(1,2]$ 中所占的长度加 1，记作 $L_n$。若 $L_n<e_n$ 则取 $G_n=L_n$。否则按[终值处的普通下降检验](Run18ValleyGate.lean)是否通过，分别取 2 或 $e_n$。取 $H_n$ 为[相邻峰值条件](Run18ValleyBlock.lean)启用时的峰值，未启用时取 2。

[统一门槛](Run18ValleyUniform.lean)等于 $\min(G_n,H_n)-1$ 对 $n\ge2$ 的下确界。取前有限项也精确对应前一段维数的同时检验。每一项有固定深度的积分式，整个无穷下确界的具体数值待定。本批 12 个模块、[27 条声明](InversionArea18.tsv)及[审计入口](InversionArea18Audit.lean)。

## 统一单点判据的三个曲线条件

用 $C_k$ 表示 $n+1$ 维的真实支撑分界曲线，取 $e_n=C_n(w_n)$、$P_n=\max C_n$、$c=1+t$。对全部维数和 $0<\beta<t$ 同时成立的普通、强制两种单点判据，[现已化为三个充要条件](Run18AnchorGlobal.lean)。对每个 $n\ge2$，检查所有曲线低于 $\min(c,e_n)$ 的值是否严格大于前面的值。若 $e_n<c$，还需在某条曲线上找到 $u<v$ 使 $C_k(u)\ge e_n=C_k(v)$。最后当 $n=2$、$P_n<e_{n-1}$ 或 $e_n<P_n=e_{n-1}$ 时，要求 $c\le P_n$。

[端点符号](Run18AnchorRule.lean)已含实际维数 3。[右端点排除](Run18AnchorPeak.lean)给出在特定峰高关系下出现失败的有限维数范围。这一归约仍需反查各条真实曲线才能认定原稿的 $B_7^+$。本批 10 个模块、[29 条声明](AnchorTests18.tsv)及[审计入口](AnchorTests18Audit.lean)。

## 最小稳定维数的反函数与峰值渐近式

取 $p_j$ 为 $j+1$ 维最后一条支撑分界曲线的最高阶数减 1，$T_d=\sup_{j\ge d}p_j$。这里保留旧维数的全部竞争支撑。$p_j$ 与只比较两个指定分布所得的峰值需要分别研究。

[并列判据](Run18EnvelopeTie.lean)给出旧熵范围内新增支撑胜出的充要条件 $\beta\le p_j$。[有限检验范围](Run18EnvelopeTail.lean)包含取到 $T_d$ 的下标。对 $d\ge2$，[最小稳定维数](Run18EnvelopeInverse.lean)超过 $d$ 当且仅当 $\beta\le T_d$。[各台阶](Run18EnvelopeSteps.lean)的阶数区间为 $(T_{d+1},T_d]$，允许空区间。稳定维数不会等于 2，且在 $\beta>T_2$ 时为 1。

[渐近式](Run18EnvelopeLimit.lean)为 $2T_d\log d\to z^\dagger$。对于任意 $q>1$，当 $d$ 充分大时，[区间检验](Run18EnvelopeWindow.lean)在 $[d,d^q)$ 中给出一个取到最高值的下标。没有据此推断各曲线本身单峰或相邻峰值递减。本批 9 个模块、[26 条声明](InversePeaks18.tsv)及[审计入口](InversePeaks18Audit.lean)。

## 单点差值、有限维检验与统一门槛

设 $a=\alpha-1$。实际维数为 $n+1$ 时，代码把单点差值写作 `terminal18Delta n (1+a)`。[三个符号](Run18TerminalSign.lean)与末条分界曲线端点的关系已在 $n\ge3$ 时核验。[递推定理](Run18TerminalRelay.lean)现可直接用于单点判据。

固定 $\varepsilon>0$，令 $v=\sqrt{z^\dagger/\varepsilon}$，$K=\max(3,\lfloor v/\varphi(v)\rfloor)$。对全部 $a\ge\varepsilon$，[定理 41 的两条等价关系](Run18TerminalFinite.lean)在所有维数成立，当且仅当在第 3 至 $K+1$ 维都成立。这里仍保留三维作为独立输入。

[统一门槛](Run18TerminalGlobal.lean)是使两种判据在所有维数及 $0<a<t$ 上同时成立的最大非负 $t$。有限维失效集合限制在 $a\ge\varepsilon$，加入 `triadOrder - 1` 后取下确界。下界趋零时结果收敛到统一门槛。若下界已不超过门槛，结果就已精确。[失效见证](Run18TerminalObstruction.lean)证明统一门槛严格小于所加的数。

仍需对实数集合取下确界。这里尚未证明正数值下界和猜测的具体门槛，也没有完成定理 41、70 全文。本批 11 个模块、[35 条声明](TerminalTest18.tsv)及[审计入口](TerminalTest18Audit.lean)。

## 强制下降与此后每一维均达标的首次维数

固定 $0<c<z^\dagger-z_*$，考察支撑数之比达到 $\exp(c/(2\beta))$。在两个熵值上允许任意并列极小值，要求所有选择都达标，可以使用严格或非严格比较。甚至可以[指定一对不随维数改变的熵值](Run18ForcedPair.lean)，在此处要求严格超过门槛。

上述检验及其从某一维开始此后每维均成立的版本，在充分小的 $\beta>0$ 时都存在[最小达标维数](Run18ForcedLimit.lean) $m$，满足 $2\beta\log m\to z_*+c$。[误差估计](Run18ForcedUniform.lean)对开区间内任意紧子区间上的 $c$ 一致。这里没有推出每个固定阶数下的单调性。

只要求发生下降时，[单侧上界](Run18ForcedFirst.lean)对普通与强制两种约定均成立。定理 41 的精确渐近等价式仍待核验。本批 7 个模块、[15 条声明](ForcedDrop18.tsv)及[审计入口](ForcedDrop18Audit.lean)。

## 引理 67 的对照与命题 68 的递推判据

复核发现[引理 67](Orbit12Transfer.lean)已在 [Grid15 清单](Grid15.tsv)中，旧维数在代码里记为 $n$。证明包括新增满支撑解与均匀解并列的情形。[跨多维传递](Run18RelayChain.lean)可以记录见证强制下降的均匀端点。

[单步充要判据](Run18RelayEquivalence.lean)使用包含偏移量 1 的阶数。假设旧维数已有普通及强制下降规则，强制下降可由均匀端点见证，旧门槛 $b$ 位于所测开区间 $(1,c)$ 内，新增分界曲线 $F$ 的端点高度 $e$ 低于 $b$。则新维数两种下降规则同时成立，当且仅当曲线每次取到低于 $e$ 的值时均严格高于此前所有值，且某处严格超过 $b$。后一项的必要性来自旧门槛上的[最后一条分界曲线判据](Run18RelaySplit.lean)。

[有限区间归纳](Run18RelayInduction.lean)及[单个候选分布的充分检验](Run18RelayPeak.lean)已通过。本批 10 个模块、[24 条声明](ReversalTransfer18.tsv)及[审计入口](ReversalTransfer18Audit.lean)。命题 68 所用低维初始结论和数值输入仍需独立证明。

## 定理 39 的维数截断与最小稳定维数

[截断公式](Run18AtlasBase.lean)核验原稿常数 $R=1+\lceil v/\varphi(v)\rceil$，其中 $v=\sqrt{z^\dagger/\beta}$。更小的 $K=\max(1,\lfloor v/\varphi(v)\rfloor)$ 也足够。

[最小稳定维数](Run18AtlasStable.lean) $d$ 等于 1 与所有超过熵下界 $\lceil e^h\rceil$ 的最优支撑数中的最大值。对每个 $n\ge d$，直至 $\log d$ 的全部最优支撑数集合与 $d$ 维相同，超过这一熵后恰为单元素集 $\{\lceil e^h\rceil\}$。两个要求同时成立的最小正整数恰好是 $d$。

[维数测试](Run18AtlasTest.lean)只需在 $2\le r\le K$ 内判断 $r$ 维的满支撑解是否在某个 $0<h\le\log(r-1)$ 时取到极小值。[精确指数尺度](Run18AtlasLimit.lean)为 $2\beta\log d\to z^\dagger$。[普通与强制下降](Run18AtlasReverse.lean)若存在，首次出现的维数均不超过 $d$。

本批 8 个证明模块、[19 条声明](SupportAtlas18.tsv)及[公理审计](SupportAtlas18Audit.lean)。测试仍有关于熵的存在量词，含孤立并列点的全部转折熵有序枚举尚未完成。

## 定理 198 的端点、三标签排除与扩大区域均已核验

[最终合并](Diagonal17Conclusion.lean)在 Lean 内构造了整张表的实数误差界。两个端点正性与三标签排除已经解除额外数值前提。排除结论要求三个正质量严格有序、支撑数为三、满足价格解方程以及系数为正的仿射幂驻点关系，推出指定方向的对角检验不能成立。覆盖所有 $\alpha>1$，不需要局部极小假设。

[扩大区域](Diagonal18Cells.lean)覆盖 $0<x\le371/192$、$y>0$、$x+y\le385/96$、$1/8\le t\le1/4$。核函数严格大于 $0.0000023(xy(x+y))^2$。另见[原区域端点极小性与单峰性](Diagonal18Full.lean)及[内部插值增益](Diagonal18Gain.lean)。

新网格含 20,539 个节点、41,078 个端点比较、61,617 个整数点积。1,136 条向量对应与 1,792 个权重、124,416 个直接核验的样值全部合并。整表及应用审计共 17,768 条声明，与已有记录重合 11,488 条，新增 6,280 条。[反查](Probe17EndGraph.lean)分别确认两个最终结论的 31,961 和 31,960 项指定依赖。声明、算术运算和依赖数采用不同口径。

[独立复核程序](make_diagonal17.py)重建的 [423 份输入](Diagonal17Sources.tsv)与分批核验使用的原始源码逐字节一致。构建命令见 README。仅核对源文件摘要不能替代内核编译。早期补充包与本次新网格分开计数。

## 推论 38 的最大下降与首次达到给定倍数的维数

[一致律和配对结论](Run18DropUniform.lean)给出任意维数下最大支撑比的对数主项。两个指定熵处的每一对极小值都实现这一主项。对 $0<c<z^\dagger-z_*$，[最小维数](Run18DropResult.lean)在充分小的正 $\beta$ 下存在，并有 $2\beta\log n_c\to z_*+c$。另有[取整误差界](Run18DropFirst.lean)。本批 10 个常规模块、[26 条声明](LargestDrop18.tsv)及[审计入口](LargestDrop18Audit.lean)。

下列原有条目记录各阶段的证明范围。定理 37、198 早期尚未完成的步骤以当前核对表和最新合并声明为准。

## 定理 37 的一致支撑律已完成

[统一误差公式](Run18LawUniform.lean)先固定任意正误差，再选同一个充分小的阶数范围，最后量化所有有限维、正可行熵及任意全局极小值。这允许维数变化、熵变化和极小值并列。此结论没有给出全区间的数值收敛速度。

[根方程与分段曲线](Run18LawProfile.lean)证明了整个 $u>D$ 上的唯一性、两段严格单调、峰值和线性段。正有限衰减率下的[极小值和支撑数联合极限](Run18CrestResult.lean)配合[严格最小性](Run18CrestMinimum.lean)，覆盖定理的第二项。证明另有[有限与无穷尺度分类](Run18LawCases.lean)和[任意变化输入](Run18LawLimit.lean)的收敛结论。本批共 7 个模块、[14 条声明](UniformLaw18.tsv)及[审计入口](UniformLaw18Audit.lean)。

## 定理 37 的双零极限

设 $\beta\downarrow0$，$h>0$，$2\beta h\to0$，$(-2\beta\log h)_+\to0$，且 $\min(z_*,2\beta\log n)\to v$。允许维数、正熵和全局极小值随参数同时变化，允许并列极小值。则支撑数满足 $2\beta\log r\to v$，包括 $v=0$。若 $v>0$，还得到 $W/(h\sqrt{\beta})\to\sqrt v/(1-e^{-v/2})$。只要求截断后的环境尺度收敛。

先对两个独立标签的价格界取平均，证明全体有限概率律的[宽度下界](Run18GiniBound.lean)。再用[乘积下界](Run18GiniGap.lean)和[有限代价竞争者](Run18GiniPlan.lean)排除应有正极限却塌缩到零的情形。合并陈述见[双零极限](Run18GiniMatch.lean)。本批 18 个模块、[36 条声明](GiniLower18.tsv)，另附[公理审计](GiniLower18Audit.lean)。全尺度一致结论仍需最后合并。

## 定理 198 的整数点积合并

[115 行合并证明](Word17Joined.lean)覆盖 20,539 个节点的 61,617 项整数点积。点积部分审计了 4,256 条声明，包括已公开的 `word17_list`。合并部分另有 3 条。整数等式无待证前提，实数比较仍以向量绑定、权重和样值条件为输入。

[复核脚本](make_products17.py)用公开表重建 48 页向量和 115 行点积证明，核对 [169 份源码摘要](Products17Sources.tsv)及[分模块公理清单](Products17Counts.tsv)。全部源码已与原始 Lean 输入逐字节比对。可在新目录独立复编，命令见 README。

## 定理 37 的两个显式外侧区域

记 $D=(-2\beta\log h)_+$，$t=2\beta h$，$T=2\beta\log n$。在任意有限维和正可行熵下，任一全局极小值的实际支撑数 $r$ 满足以下界。

* 若 $0<\beta\le1$ 且 $D\ge4$，则[恰有两个正坐标](Run18ApexFour.lean)。在 $0<h<\log 2$ 时可用[更强门槛](Run18ApexDepth.lean) $D>2\log(1+2z^\dagger)$。
* 若 $0<\beta\le1/5$，且 $D\ge4$ 或 $t\ge4$，则 $\min(T,\max(t,U(D)))=t$，且 $0\le2\beta\log r-t\le2\beta\log2$。

[质量比上界](Run18ApexRatio.lean) · [有效支撑上界](Run18ApexCeiling.lean) · [两端统一结论](Run18ApexUniform.lean) · [14 条声明](OuterBounds18.tsv) · [审计入口](OuterBounds18Audit.lean)。全尺度一致律仍未完成。

## 定理 37 的支撑极限与分支形状

在 $0\le d\le z_*/2$ 上，令 $U(d)$ 为方程

$$I(d,u)=\exp((d+u)/2)-1-u-\sqrt{d}\sqrt{u}=0$$

在 $[z_*/2,z^\dagger]$ 上的唯一根。在 $d\ge z_*/2$ 时取 $U(d)=\max(z_*-d,0)$，两种定义在接点一致。$U$ 在非负轴上[连续](Run18CrestContinuous.lean)，在根分支的闭区间上[严格凹](Run18CrestConcave.lean)，在 $[0,D_*]$ 上严格递增，在 $[D_*,z_*]$ 上严格递减，[峰值](Run18CrestShape.lean)为 $U(D_*)=z^\dagger$。证明使用 $I$ 的联合严格凸性和[接触点的二次下界](Run18CrestContact.lean)，无需对隐式根求导。

在 $D\to D_0\in(0,\infty)$，$2\beta\log n\to T\in[0,\infty]$ 时，令 $u_*=\min(T,U(D_0))$，若 $T=\infty$ 则取 $u_*=U(D_0)$。对任意选取的全局极小值，实际支撑数 $r$ 与极小值满足[联合极限](Run18CrestResult.lean)

$$2\beta\log r\longrightarrow u_*,\qquad \frac{W}{h\sqrt\beta}\longrightarrow g_{D_0}(u_*).$$

[标量极小点唯一性](Run18CrestMinimum.lean)已解除上一批中的条件。全尺度一致律仍待证明。共 [47 条声明](SupportCurve18.tsv)和[审计入口](SupportCurve18Audit.lean)。

## 定理 37 的正有限衰减率与极小值

设 $\beta\downarrow0$，$h>0$，$D=(-2\beta\log h)_+\to D_0\in(0,\infty)$，$2\beta\log n\to T\in[0,\infty]$。每次任取全局极小值 $p$，有

$$\frac{W(p)}{h\sqrt{\beta}}\longrightarrow \min_{0\le u\le T} g_{D_0}(u),\qquad
g_d(u)=\frac{\sqrt{(\sqrt d+\sqrt u)^2+(\sqrt d-\sqrt u)_+^2}}{1-\exp(-(d+u)/2)}.$$

当 $T=\infty$ 时在所有非负实数上取最小值。[两种极限](Run18RaceResult.lean)都证明了最小值取到。若 $r$ 表示实际支撑数，则 $2\beta\log(r-1)$ 的[每个聚点](Run18RaceCluster.lean)均达到此最小值。收敛引理以标量极小点唯一为前提，该前提现已证明。本批只核定了定理 37 的极小值极限部分。

对一个原子质量为 $1-\delta\ge1/2$、其余 $m\ge1$ 个正质量相等的分布，令 $y=-2\beta\log\delta$，$u=2\beta\log m$，以 $N(y,u)$ 表示 $g_y(u)$ 的分子。[有限维误差](Run18RaceBand.lean)满足

$$N(y,u)-8\sqrt\beta\le\frac{\sqrt\beta W}{\delta}\le N(y,u)+\frac{2\beta}{\sqrt y}.$$

[小尾部下界](Run18RaceSmall.lean) · [比较分布取整](Run18RaceMove.lean) · [46 条声明](RareCost18.tsv) · [审计入口](RareCost18Audit.lean)。

## 定理 36 的最大例外支撑与上界取到的证明

记 $s=\sqrt{z^\dagger}$，临界极小点为 $1+d$，$D_*=z^\dagger d^2$。在原稿指定的输入

$$h=\exp(-D_*/(2\beta)),\qquad n=\left\lceil\exp(z^\dagger/(2\beta))\right\rceil$$

下，充分小的 $\beta>0$ 均有全局极小值。任意极小值的实际支撑数 $r$ 与所有维数及熵水平上的最大例外支撑数 $S_\beta$ 满足

$$2\beta\log r\longrightarrow z^\dagger,\qquad 2\beta\log S_\beta\longrightarrow z^\dagger.$$

[存在性与两个极限](Run18RareResult.lean) · [同时排除所有 P 型极小值](Run18RareUniform.lean) · [有限维比较式](Run18RareOpt.lean)。

设一个原子质量为 $1-\delta\ge1/2$，其余 $m$ 个正质量相等，取 $K=\sqrt{2\log m}$ 和 $L=\sqrt{-2\log\delta}$。有

$$\delta(K+L-8)\le W,\qquad L\le K\ \Longrightarrow\ W\le\delta(K+L+2/L).$$

[下界](Run18RareRow.lean)包含 $m=1$。[上界](Run18RareUpper.lean)对任意剩余质量都成立。无需比较 $K$ 和 $L$ 时还可取 $t=\sqrt{\log(m/\delta)}$，得到 $W\le\delta(2t+1/t)$。

令 $a=\sqrt{D_*}$。[单变量证明](Run18RareSeparation.lean)给出 $a(x+a)-1+\exp(-(D_*+x^2)/2)$ 在 $[0,s)$ 的每个闭子区间上的严格正下界。由此不需要数值寻优，也不需要选择极小值分支。共 29 个模块和 [67 条声明](RareProfile18.tsv)。

## 定理 36 的例外支撑数上界

固定 $\beta>0$，在所有维数和可行熵中对非 $P$ 型全局极小值取[最大支撑数](Run18DaggerMaximum.lean) $S_\beta$。如无例外则取 1。已证明

$$2\beta H^*_\beta\le 2\beta\log S_\beta \le \max\{0,z^\dagger+\beta\log(2\pi z^\dagger/\beta)\}.$$

在 $z>z_*$ 的范围，令 $z(1+(v-1)^2)/2-\log(1+zv)$ 在 $[1,2]$ 上的最小值为零的[参数唯一](Run18DaggerUnique.lean)，满足 $z_*<z^\dagger<3$。唯一极小点为 $1+d$，满足 $d(1+z^\dagger(1+d))=1$ 和 $0<z^\dagger d^2<1/4$。

证明在两个仿射下界相交处[分割割线](Run18DaggerSecant.lean)，再用[两个相等小原子的变分条件](Run18DaggerScore.lean)。[有限维上界及渐近区间](Run18DaggerSize.lean)表明所有极限点都在 $[z_*,z^\dagger]$ 内。[同尺度的下界](Run18RareResult.lean)已在后续批次补齐。共 13 个模块和 [25 条声明](SupportCeiling18.tsv)。

## 定理 35 的极小值、支撑数、最大原子与例外熵上确界

取 $\beta=\alpha-1>0$，记 $z_*$ 为方程 $e^{z/2}=1+z$ 的[唯一正根](Run18FloorRoot.lean)。$P$ 型指支撑上均匀，或除一个较小正质量外其余正质量相等。若某个有限维度的全局极小值中至少有一个不属此类，就把相应熵记入例外集合。该集合与零的并集有有限上确界 $H^*_\beta$，且 [阈值定理](Run18FloorStar.lean) 给出

$$2\beta H^*_\beta\longrightarrow z_*\qquad(\beta\downarrow0).$$

下界由[严格比较](Run18FloorWitness.lean)构造有限维例子。上界从[非 P 型极小值的必要条件](Run18FloorReduction.lean)推出。固定 $z_*<z<w$，取 $c=\min(1/4,(z/2-\log(1+z))/z,(w-z)/(4z))$。只要 $\beta\le1/4$ 且 $\beta(13/c+3)^2<w$，所有满足 $2\beta h\ge w$ 的有限维极小值均属 $P$ 型，结论包括并列最优的情形。

当 $2\beta h\to t>0$，$2\beta\log n\to T\in[t,\infty]$ 时，令 $u=\min(T,\max(t,z_*))$。任取一列可行熵上的极小值，其宽度 $W$、支撑数 $r$ 和最大原子 $a$ 满足

$$\sqrt{\beta}W\to\frac{(1-e^{-t/2})\sqrt u}{1-e^{-u/2}},\qquad 2\beta\log r\to u,\qquad a\to\frac{e^{-t/2}-e^{-u/2}}{1-e^{-u/2}}.$$

[维数尺度的有限和无穷极限](Run18FloorProfiles.lean)均由[联合极限](Run18FloorResult.lean)推出。后者只要求截断后的尺度收敛，允许原维数尺度振荡。共 40 个模块、[100 条声明](LowerProfile18.tsv)。可用 `lake build LowerProfile18` 和 `lake env lean LowerProfile18Audit.lean` 复核。

## 固定 Rényi 熵的极大值二阶展开

令 $n=m+1$，$K_n=\sqrt{2\log n}$，$k=K_m$，$R=\exp((1-\alpha)h/\alpha)$，$G(x)=\varphi(\Phi^{-1}(x))$。记 $M_n$ 为独立标准高斯选择问题在给定熵 $h$ 下的最大宽度。对每个固定的 $\alpha>1$ 和 $h>0$，有

$$\lim_{m\to\infty}\frac{k}{\log k}\bigl[M_{m+1}-(1-R)K_{m+1}-G(R)\bigr]=-(1-R).$$

[二阶极限与原稿展开](Run18ValueLimit.lean) · [显式余项](Run18ValueResidual.lean) · [余项上界的极限](Run18ValueDecay.lean)。这里修正项中使用 $m=n-1$。这是定理 17 固定熵部分的加强，其余结论仍分开核对。

当 $m\ge2$，$k\ge1$，$\alpha>1$，$0<h<\log n$ 且 $(\alpha-1)^2\log n\ge0.92$ 时，设 $L=\sqrt{k^2-2\log k}$，$D=m^{1-\alpha}/R^{\alpha-1}$，则有[无需解头部质量方程的有限维界](Run18ValueEffective.lean)

$$\left|M_n-(1-R)L-G(R)\right|\le\frac{\sqrt{2\pi}}{k}+D\left(k+\frac{G(R)}R+\frac{G(R)}{1-R}\right).$$

若只估计一个大质量 $b$ 和 $m$ 个相等正小质量组成的分布的宽度，用 $b$ 替换 $R$ 后只需保留[第一项误差](Run18ValueError.lean)，条件仅为 $m\ge2$。证明使用对数分布函数的支撑直线，对平移最大值的下尾概率积分。[42 条声明](ValueExpansion18.tsv)。

综合稿 215 项中，已核对完整陈述 24 项，部分对应 49 项，未核定 142 项，合计 191 项尚未完全核定。见[论文对照表](README.md)。下文保留各批次记录，早期数字只适用于相应版本。第 44、45、51、113、170 项由更强结论推出，原数值推导未逐行复核。

## 熵为 log 2 时的阶数必要条件

令 $n\ge3$，$m=n-1$，$k=\sqrt{2\log m}$，$\lambda=1/(\sqrt\pi\log 2)$，$c=1/\sqrt{2\pi}$。若阶数 $\alpha>1$、熵为 $\log 2$ 时存在一个大质量和 $m$ 个相等正小质量组成的极大解，则对**每个** $z\ge0$ 都有
$$\alpha-1>\frac{\lambda-(c/\log 2)(e^{-z^2/2}/(1+z^2)+1/(1+k^2))}{k+z}-\frac{2}{k^2}.$$
[排除定理](Run18BarrierExclude.lean)表明，任一参数违反这个严格界时，极大解集非空且其中没有该形状。[单坐标估计](Run18BarrierProfile.lean)还给出任意概率向量在指定一个内点质量时的宽度上界。

取 $K_n=\sqrt{2\log n}$。在同一熵水平上，对所有使该形状最优的阶数，一致成立
$$\frac{1}{\alpha-1}\le\frac{K_n+\sqrt{2\log K_n}}{\lambda}-1-\frac{\log 2}{2}+o(1).$$
[有限维界](Run18BarrierConstant.lean) · [显式趋零余项](Run18BarrierSpeed.lean) · [一致极限](Run18BarrierLimit.lean)。这给出定理 212 展开式相关的单侧估计。匹配的反向界、共存及位置结论仍待形式化。

[本批 63 条声明](OrderObstruction18.tsv)可用 `lake build OrderObstruction18` 和 `lake env lean OrderObstruction18Audit.lean` 复核。

## 高斯选择的分组不等式与香农熵最优常数

任取两个长度可以不同的有限概率向量 $q,r$ 和 $0<b<1$，[双组定理](Run18MixAppend.lean)给出
$$W(bq,(1-b)r)\le bW(q)+(1-b)W(r)+\sqrt2\,G(b).$$
证明用到[补零不变性](Run18MixInject.lean)、[不相交正支撑上的独立性](Run18MixFace.lean)与[两次上尾期望比较](Run18MixProduct.lean)。[差分布](Run18MixDifference.lean)和[缩放公式](Run18MixScale.lean)给出方差为 2 时的常数。

取 $H_1(p)=-\sum_i p_i\log p_i$。[香农熵界和全部等号情形](Run18MixSharp.lean)为
$$W(p)\le H_1(p)/(\sqrt\pi\log 2).$$
恰好在单点质量或两个正质量各半时取等。仅有两个正坐标时，任取其一 $p_i$，宽度恰为 $\sqrt2\,G(p_i)$。结合[单组贡献界](Run18BinarySingle.lean)，覆盖引理 211 的完整陈述。这组结果不依赖数值表。

[本批 54 条声明](Shannon18.tsv)可用 `lake build Shannon18` 和 `lake env lean Shannon18Audit.lean` 复核。

## 引理 211 的严格收缩与单组贡献界

对任意实偏移和至少两个独立标准正态坐标，[分位数映射](Run18BinaryContract.lean)在任意两个不同输入之间严格收缩。对实际的移位最大值 $X=\max_i(Z_i+a_i)$，[中心化后的上尾期望](Run18BinaryValue.lean)在任意实阈值 $z$ 都满足
$$\mathbb E(X-\mathbb EX-z)_+ < \varphi(z)-z\Phi(-z).$$

[单组贡献定理](Run18BinarySingle.lean)适用于任意概率为 $0<b<1$ 的可测事件。若在该事件内选中标签 $i$ 的联合概率为 $bq_i$，该组对总期望的贡献至多为 $bW(q)+G(b)$。当 $q$ 至少含两个正坐标时严格小于此界。允许零质量标签、额外随机化及依赖高斯坐标的分组事件。

取 $G(p)=\varphi(\Phi^{-1}(p))$ 且端点值为零。[二元熵弦界](Run18BinaryProfile.lean)在 $[0,1]$ 上给出
$$\sqrt 2\,G(p)\le\frac{-p\log p-(1-p)\log(1-p)}{\sqrt\pi\log 2},$$
恰在 $0,1/2,1$ 取等。双组比较与一般香农熵界见 [Shannon18](Shannon18.tsv)。

[本批 68 条声明](GroupBounds18.tsv)可用 `lake build GroupBounds18` 和 `lake env lean GroupBounds18Audit.lean` 复核。

## 定理 198 的扩大区域与更强条件下界

[网格覆盖的充要条件](Run18CellSharp.lean)已无条件通过。采用现有 $23\times23$ 插值模板，给定 $A>1/64$、$B\ge2$，整个区域 $x,y>0$、$x\le A$、$x+y\le B$ 可以覆盖，当且仅当
$$A\le371/192,\qquad B\le385/96.$$
上限刻画这些模板的覆盖能力。未由此推断外部函数会变号。两个可用中心并列时，证明选取编号较小者。

保留两端实数网格的包围前提 `D17Rounding`，[cell18_region](Run18CellRegion.lean) 在扩大的区域上对所有 $1/8\le t\le1/4$ 证明
$$K(x,y,t)>2.3\cdot10^{-6}\,[xy(x+y)]^2.$$
该下界对每个被覆盖的正坐标点也成立。两个端点阶数下，归一化商的解析延拓在被覆盖的实点上实部大于 $2.3\times10^{-6}$，包括重合线上的实点。原商只在分母非零处使用。[配对节点](Run18CellProduct.lean)和[改进权重](Run18CellWeights.lean)将单次插值余项上界降到 $9.12\times10^{-8}$。

[本批 34 条定理](CellBounds18.tsv)含无条件的覆盖结论和带前提的二维估计。样值与点积的完整合并另行核验。可执行 `lake build CellBounds18` 和 `lake env lean CellBounds18Audit.lean` 复核。

## 充分常数降至 0.92，改进维数截断的次项

令 $b=\alpha-1>0$，$0<h<\log n$。[poly18_all](Run18PolyFinal.lean) 给出新的充分判据
$$b^2\log n\ge 0.92.$$
在这个范围内，极大值分布恰为一大其余相等分布的 $n$ 种排列，首次完整层和永久停止层的最小值均为 1。旧充分常数为 1.14，尚未证明 0.92 最优。

当 $0<b\le0.23$ 时，另令 $f=2/\sqrt\pi$，$R=f+1/(bf)+4bf^3/3$，$E=R\sqrt{2\pi}\exp(R^2/2)$。[直接判据](Run18PolyLaw.lean)为 $n>E$。[精确展开与余项](Run18PolySeries.lean)给出
$$0<\log E-\left(\frac{\pi}{8b^2}+\frac{1}{b}-\log b+C_0\right)<4.5b,\qquad C_0=11f^2/6+\log(\sqrt{2\pi}/f).$$
这将充分截断对数的 $1/b$ 项系数从 2 降到 1。实际相变维数的次项仍待确定。[阶数序列判据](Run18PolyWindow.lean)允许上述两类充分条件交替使用。

证明以[五次展开](Run18PolyFifth.lean)和[联合位移的二次上界](Run18PolyTransit.lean)处理两个间隙，包含零间隙。[中间区间的缩放比较](Run18PolyScale.lean)在两端有相同上界。本批 [30 条定理](FifthBounds18.tsv)可通过 `lake build FifthBounds18` 及 `lake env lean FifthBounds18Audit.lean` 复核。

## 定理 198 的实数样值误差界

对 $i=0,\ldots,63$，取整数 $c$，假设 $4\nmid c$、$|c|\le3552$，且 $|c|<1664$ 或 $2592\le |c|$。令 $x_i$ 为经核验的求积节点，$m$ 为查表并按符号对称处理后的非负整数。[sample18_real](Sample18Real.lean) 无条件给出
$$m\le 10^{36},\qquad |\Phi(x_i-c/192)-m/10^{36}|\le 10^{-57}+3/(4\cdot10^{36}).$$

[前 104 批](Sample18Range.lean)有 1,248 行，每行 64 项，共 79,872 个表项。负方向由对称性得到，尾部另有解析证明。**本次合并不含 $1664\le|c|<2592$**。表中共需 124,416 项。余下批次和点积还需要合并，两个二维端点的实数全域正性仍未由本批结果推出。

[独立复核脚本](make_samples17.py)使用向量核验所用的六份公开整数表。脚本重建 104 批检验源码和公理审计入口，核对 [116 份源码摘要](Samples17Sources.tsv)。第一条命令只核对源码。后两条命令使用 Lean 4.16.0 从新目录重编这一专项，计算可能需要数小时。Python 3.10 及以上版本只用标准库。

```sh
python -B make_samples17.py
lake build +Fx17Final
lake env python -B make_samples17.py sample-check --replay
```

[逐模块公理审计](Samples17Counts.tsv)覆盖 11,237 条定理，逐条只接受 propext、Classical.choice、Quot.sound 的子集。每个模块将定理全名、制表符和逗号分隔的有序公理名按行排序，以 LF 结尾后计算 SHA-256。[独立依赖检查](Sample18Reach.lean)从实数误差结论回溯到 1,248 个行证明、9,984 个分块证明和 11 条指定引理。该专项与默认 Lake 目标分别复核。

## 极大值的全维充分常数降到 1.14

令 $b=\alpha-1>0$ 且 $0<h<\log n$。若
$$b^2\log n\ge1.14,$$
则 [sharp18_all](Run18SharpFinal.lean) 证明极大值分布恰好是 [full18Law](Full18Formula.lean) 的 $n$ 种排列，均为一大其余相等。两个最小层数都是 1。此前的充分常数为 2.01，尚未证明 1.14 最优。

还可以直接检验 $n>E_b$，其中
$$R_b=4/\sqrt\pi+\sqrt\pi/(2b),\qquad E_b=R_b\sqrt{2\pi}\exp(R_b^2/2).$$
以旧半径 `peak18Radius` 得到的初等维数截断记为 $E_{\rm old}$。[取整前的比较](Run18SharpSave.lean)给出 $\log E_{\rm old}-\log E_b>1/b+10/\pi$。对所有 $b>0$，有
$$\log E_b=\pi/(8b^2)+2/b-\log b+8/\pi+\log(\pi/\sqrt2)+\log(1+8b/\pi).$$

证明的关键是[联合使用两个间隙](Run18Pair.lean)。对两个非负间隙 $d,e$ 和上段割线率 $U$，令 $c=bU$。例外分裂条件推出 $ec(1+cd/2)<1$。[加强的割线估计](Run18Rise.lean)给出中间斜率 $S$ 的限制 $bS^2<9/2$。在 $2bU^2=1$ 处分段，得到[总位移的统一上界](Run18Large.lean)。将此界[用于极大值的必要条件](Run18SharpCut.lean)就得到新半径。

若 $C>\pi/8$，则[显式维数截断](Run18SharpScreen.lean)在 $C\ge1.14$ 时为零。其余情形取 $\lfloor E_\delta\rfloor$，其中 $\delta$ 是 0.23 和方程 $(1.8+8/\pi)\delta^2+2.23\delta=C-\pi/8$ 的正根中较小者。[序列判据](Run18SharpInputs.lean)把改进传递到[共同最小正层数及最小加法常数](Run18SharpTransfer.lean)。共 15 个模块和 [35 条声明](SharpBounds18.tsv)，可用 `lake build SharpBounds18` 和 `lake env lean SharpBounds18Audit.lean` 复核。

## 任意给定序列的共同最小停止层数

给定 $a_n>1$、$h_n\in\mathbb R$，若所有 $n>D$ 都满足[初等充分判据](Run18AllInputs.lean)，则[同时分类定理](Run18Sequence.lean)给出适用于全部正整数维数的首次完整正层数、永久完整的最小正层数，以及使带标签的极大值解数始终不超过 $n+K$ 的最小非负整数 $K$。

先取 1 和 $1\le n\le D$ 各维[永久层数](Run18Joint.lean)的最大值 $B$。在这有限多个维数上逐层比较解数，取 $1,\dots,B$ 中[首次全部命中](Run18Simul.lean)的一层。第零层对所有维数同时完整当且仅当没有任何内部熵输入。[最小加法常数](Run18Budget.lean)等于 0 和前 $D$ 维各自的解数减去维数所得差的最大值。有限比较仍用到实数精确比较和积分。

有两类可显式确定 $D$ 的充分条件。

* 若 $a_n\ge1+b$，其中 $b>0$ 固定，取 [run18Limit](Run18Envelope.lean)。
* 若 $n>N$ 时 $(a_n-1)^2\log n\ge C>\pi/8$，取 $D=\max(N,D_C)$。当 $C\ge2.01$ 时取 $D_C=0$。否则将同时满足下列两式的最大 $0<b\le0.23$ 代入 `run18Limit` 得到 $D_C$。
$$\pi/8+13b/4+(2+18/\pi)b^2\le C,\qquad 33b/4+2b^2\le C.$$
[两个二次根式](Run18Screen.lean)显式给出这个 $b$。维数截断只主张充分性。最小性对应两种停止层数和加法常数。

共 8 个模块和 [26 条声明](Sequence18.tsv)，用 `lake build Sequence18` 和 `lake env lean Sequence18Audit.lean` 复核。

## 允许有符号端点值的严格插值

取 $x,y>0$，三项高斯选择概率为 $a>b>c>0$。写 $U_t=a^t-b^t$、$V_t=b^t-c^t$、$\Delta(r,s)=U_sV_r-U_rV_s$。若 $0<r<t<s\le1$，令
$$p=\frac{\Delta(t,s)}{\Delta(r,s)},\qquad q=\frac{\Delta(r,t)}{\Delta(r,s)}.$$
[比值 $U_t/V_t$](Run18Ratio.lean) 严格递增，[两个系数](Run18Weights.lean) 均严格为正且 $p+q>1$。无论两端值的符号如何，高斯核及其除以 $[xy(x+y)]^2$ 的归一化形式均满足[严格不等式](Run18Field.lean)
$$K(t)>pK(r)+qK(s).$$
[三次加权中值定理](Run18Markov.lean) 允许两个端点比较同时取等。核函数扣除任意实系数的 $P U_t+Q V_t$ 后仍满足该不等式。若所得函数在两个阶数处取相同的非负值，则在 $(0,1]$ 内[两点之间严格高于该值，外侧严格低于该值](Run18Contacts.lean)。

取 $r=1/8$、$s=1/4$，[arc18_boost](Run18Bonus.lean) 在定理 198 网格区域给出内部归一化检验的下界 $(p+q)\,3.7\cdot10^{-7}$，仍需实数舍入前提 `D17Rounding`。一般插值结论无需该前提。共 9 个模块和 [19 条声明](Signed18.tsv)，可用 `lake build Signed18` 和 `lake env lean Signed18Audit.lean` 复核。

## 任意熵输入下的极大值解表与最小停止层数

对 $n\ge1$、$\alpha>1$ 和任意实数 $h$，[run18_fast_roster](Run18AllInputs.lean) 给出保留全部并列解的有限集合及其精确基数，坐标排列不同的分布分别计数。零熵时有 $n$ 个顶点，最大熵时只有均匀分布。$n=1$ 时两者一致。可行区间 $[0,\log n]$ 外解集为空。[端点结论](Run18Edges.lean) 同时覆盖极小值。

[run18_fast_least](Run18AllInputs.lean) 证明了[指定分层法](Run18Unified.lean)首次收齐解和此后每层都收齐解的两个最小层数。开区间外两者均为零。内部充分判据 `Run18Easy` 包括 $(\alpha-1)^2\log n\ge2.01$ 等情形。命中时只需求一个标量积分，恰有 $n$ 个一大其余相等的解，两种层数均为一。其余情形的有限公式涉及精确实数比较和积分，未给出统一运行量或浮点停止容差。

共 4 个模块和 [16 条声明](AllInputs18.tsv)。可用 `lake build AllInputs18` 和 `lake env lean AllInputs18Audit.lean` 复核。

## 端点下界无损传递与正水平集

固定 $x,y>0$，记 $K(t)$ 为 [d16Kernel](D16Kernel.lean)。若 $0<r<s\le1$ 且两个端点值均为正，则
$$K(t)>\min\{K(r),K(s)\}\quad(r<t<s).$$
[arc18_minimum](Run18Margin.lean) 给出闭区间内的精确最小值。[arc18_peak 和 arc18_level](Run18Levels.lean) 证明该函数在峰值之前严格递增，之后严格递减，峰值可在端点。每个正水平在整个 $(0,1]$ 上至多取到两次。

插值步骤使用纯解析论证。对 $0<c<b<a\le1$，向量 $(a^t-b^t,b^t-c^t)$ 是两端相应向量的线性组合，且[系数和严格大于 1](Run18GapSystem.lean)。对插值误差应用罗尔定理，控制它在三个节点外侧的符号。[arc18_strict](Run18Barrier.lean) 再利用核函数比较中的两个自由系数传递任意正下界。

应用到定理 198 时，[arc18_margin](Run18Margin.lean) 在 $1/8\le t\le1/4$ 上保留归一化检验的全部端点下界 $3.7\cdot10^{-7}$。这条应用仍以实数网格条件 `D17Rounding` 为前提。插值和形状定理本身无需网格。共 7 个模块和 [21 条声明](Interval18.tsv)，可用 `lake build Interval18` 及 `lake env lean Interval18Audit.lean` 复核。

## 用两个标签的概率比改进维数界

设 $b=a-1>0$。[peak18_all](Run18OddsFinal.lean) 把所有内部熵 $0<h<\log n$ 的统一充分条件改进为
$$b^2\log n\ge2.01.$$
此时极大值分布恰有 $n$ 个，均为一个大质量、其余质量相等，首次和永久停止层均为 1。对任意 $C>\pi/8$，[peak18_improved_limit](Run18OddsFinal.lean) 证明在充分大的维数下可统一把 $2.01$ 换为 $C$。这两条充分条件改进了先前的 $4$ 和 $\pi/4$。尚未证明原极值问题的最优常数。

证明将[两个标签的对数概率比下界](Run18Odds.lean)与同一对标签的两条斜率估计结合。[peak18_max_bound](Run18OddsCut.lean) 限制例外极大值出现的维数。[peak18_joint_test](Run18OddsLaw.lean) 给出显式充分条件 $n>E$，其中
$$x=\max\{6/\sqrt{\pi}+\sqrt{\pi}/(2b),4/\sqrt b\},\qquad E=x\sqrt{2\pi}\exp(x^2/2).$$
若 $0<b\le1/25$，[peak18_expansion](Run18OddsSeries.lean) 给出精确展开
$$\log E=\frac{\pi}{8b^2}+\frac3b-\log b+\frac{18}\pi+\log(\pi/\sqrt2)+\log(1+12b/\pi).$$
[最后一项](Run18OddsBounds.lean)严格为正且至多为 $12b/\pi$。共 8 个模块和 [23 条声明](Odds18.tsv)，可用 `lake build Odds18` 及 `lake env lean Odds18Audit.lean` 复核。

## 定理 198 的六组向量对应关系

[bind17_all](Bind17All.lean) 已证明全部 1,136 个向量与样值、权重表的对应关系，包括反射项及补零。[公理审计](Bind17Audit.lean)逐条检查了 [5,691 条声明](Vectors17.tsv)。这一步核定了整数的编码。要得到实数区域的结论，仍须合并样值误差及点积的证明。

这组核验独立于默认 Lake 目标。[复核脚本](make_vectors17.py)只使用 Python 标准库，从公开的 Lean 整数表重建 48 页字面量，并核对全部 [117 个源码文件的摘要](Vectors17Sources.tsv)。其余 69 个文件直接公开，含公理审计源码。第一条命令只检查源码。后两条命令构建前置依赖，再用 Lean 逐一核验，耗时较长。输出目录须为新目录。

```sh
python make_vectors17.py
lake build +Chunk17Vector +Fx17Final +Word17Core
lake env python make_vectors17.py vector-check --replay
```

Python 负责生成整数及核对文件。每个向量的对应关系由 Lean 内核计算核实，再分十块组合。

## 极大值何时在第 1 层就能列全

设 $b=a-1>0$。对所有有限维数和 $0<h<\log n$，[peak18_uniform](Run18Dimension.lean) 给出充分条件
$$b^2\log n\ge 4.$$
在此条件下带标签的极大值分布恰有 $n$ 个，均为一个大质量、其余质量相等。[Peak18Exact](Run18PeakLaw.lean) 用 [full18Head](Full18Formula.lean) 的次水平集积分确定大质量。首次完整和从此永久完整的最小层数均为 1。

若 $0<b\le 0.23$，[peak18_refined](Run18Dimension.lean) 允许将 4 换成
$$R(b)=b^2+b+\tfrac12(3\sqrt b+\sqrt{2\pi}/2)^2.$$
[peak18_eventually](Run18Delta.lean) 证明，对每个 $C>\pi/4$，当维数充分大时，$b^2\log n\ge C$ 就足以推出结论。维数下界与阶数、内部熵值无关。[peak18_envelope](Run18Rate.lean) 确定 $\pi/4$ 是这里所用初等上界的对数乘 $b^2$ 后的极限。原极值问题的最优常数仍待确定。

[适用区域](Run18Peak.lean)还包括三维以外的 $a\ge1.23$ 以及所有维数的已证高阶区域。共 7 个模块和 [21 条声明](Peak18.tsv)，可用 `lake build Peak18` 及 `lake env lean Peak18Audit.lean` 复核。

## 首次发生支撑下降的有限维数检验

给定 $1<a\le\alpha$，令 $x=3/\sqrt{a-1}$，
$D=1+\lfloor x\sqrt{2\pi}\exp(x^2/2)\rfloor$。
对 $n\ge d\ge D$，[jump18_laws](Jump18Law.lean) 证明在 $0\le h\le\log d$ 时，两个维数的全部极小值分布都可通过补零、去零和重排相互转换。最小值和所有最优支撑数均保持不变。在 $\log d<h\le\log n$ 时，[jump18_high](Jump18High.lean) 证明极小值分布只有一个置换类，恰有 $\lceil e^h\rceil$ 个正坐标，其中至多一个小于最大质量。

[jump18_pair](Jump18Pair.lean) 保留每一对递增熵值上的两种下降关系，分别对应某种极小值选择使支撑数下降和任意选择都使支撑数下降。两种下降都只能发生在原熵区间内。对每个 $1\le m\le D$，[jump18_test](Jump18Reverse.lean) 检查是否有 $2\le k<m$ 的带状区域积分严格为正。[jump18_first](Jump18First.lean) 证明首次通过检验的维数即相应约定下的绝对最小维数。返回零表示在所有有限维数中都不存在这种下降。内部索引从零开始，记录 $m-1$。

此界统一适用于所有 $\alpha\ge a$，常数较原稿定理 39 大。判据仍需精确实数比较和积分。按顺序列出全部转折熵值仍待验证。共 8 个模块和 [22 条声明](Reversal18.tsv)，可用 `lake build Reversal18` 及 `lake env lean Reversal18Audit.lean` 复核。

## 用占用格子数精确计数并判定何时停止

对任意有限维数 $n$、阶数 $a>1$ 和 $0<h<\log n$，[run18_total](Run18Total.lean) 计算包括并列情形在内的全部带标签极大值解数。每组重数用 $(k,l)$ 表示，最大质量出现 $k$ 次，中间质量出现 $l\in\{0,1\}$ 次，最小质量出现 $m=n-k-l>0$ 次，且 $1\le k<\lceil\exp h\rceil$。[run18_bijection](Run18Rows.lean) 证明这一组内的解与最优参数和标签分配的组合一一对应。两值分布的参数统一为 $1/2$。

第 $d$ 层中，按原有的左端点及开区间判据，记每一组命中最优参数的左闭右开格子数为 $c_{kl}$。令 $w_{k0}=\min(1,c_{k0})$、$w_{k1}=c_{k1}$。[run18_tally](Run18Occupied.lean) 证明在**任意一层**，去重后的解数等于
$$\sum_{(k,l)}\binom nk\binom{n-k}{l}w_{kl}.$$
这一公式只使用格子是否命中的信息，省去格子内选点和标签置换的枚举。格子判定仍需要实数积分及精确比较。[run18_least](Run18Stop.lean) 给出首次完整层和从此层起永久完整的最小层数。任一完整层给出的极大值解数上界为 $2^n+n2^{n-1}d$。

[run18_collision_iff](Run18Collision.lean) 还给出了充要判据。当 $d>0$ 时，恰在每组重数内部的不同最优参数 $u$ 都有不同的 $\lfloor du\rfloor$ 时，该层完整。[按正整数倍细分](Run18Refine.lean)会保持完整性。[run18_band_count](Run18Single.lean) 将前述显式内部熵区间的求和压缩到一组重数。在最高熵区间的给定条件下，首次和永久停止层都等于 1。共 16 个证明模块和 [51 条声明](MaxCount18.tsv)，可用 `lake build MaxCount18` 和 `lake env lean MaxCount18Audit.lean` 复核。

## 各熵区间内极大值的显式重数

令 $b=a-1>0$，假设 $b(1+\log n)\le 1/400$。对任意整数 $1\le j<n$ 取
$$E=\exp(-1/(25b)),\qquad g=4E/(bn).$$
[tail18_exponential](Tail18Gap.lean) 证明 $\log j+g<\log(j+1)$。当 $\log j+g\le h\le\log(j+1)$ 且 $h<\log n$ 时，[tail18_bands](Tail18Final.lean) 给出以下结果。

* 若 $j+1<n$，每个极大值恰有 $j$ 个质量为 $x$ 的标签、1 个质量为 $y$ 的标签以及 $n-j-1$ 个质量为 $z$ 的标签，且 $0<z<E/n^2\le y<x$。尚未断言最优质量三元组唯一。
* 若 $j+1=n$，极大值与极小值各有恰好 $n$ 个带标签的解。极大值有一个小质量，极小值有一个大质量。[Tail18Last.both](Tail18Model.lean) 用次水平集的积分给出两个完整解集。

[tail18_count](Tail18Delete.lean) 分别对互补的两组标签使用 Jensen 不等式。[曲率估计](Tail18Split.lean)迫使最低质量小于阈值，[tail18_shape](Tail18Shape.lean) 由此确定所有重数。较精细的熵判据允许在两组质量的熵阈值处取等。[tail18_maximum](Tail18Effective.lean) 还给出了多项式间隔版本。以上都是充分条件，常数与综合稿第 26 项不同，仍留有紧邻各个对数值右侧的小区间。共 12 个证明模块和 [31 条声明](EntropyBands18.tsv)，可用 `lake build EntropyBands18` 和 `lake env lean EntropyBands18Audit.lean` 复核。

## 任意有限维的低阶极小值与精确解数

固定 $n>1$ 和 $\varepsilon>0$。[full18_explicit](Full18Count.lean) 给出一个公共的 $b>1$，使得对所有 $1<a<b$ 和 $\varepsilon\le h<\log n$，极小值分布恰有 $n$ 个。任选一个标签赋予质量 $x$，其余各点的质量都等于 $(1-x)/(n-1)$，其中 $1/n<x<1$。[质量公式](Full18Formula.lean)给出的 $x$ 等于 $1/n$ 加上满足 $t^a+(n-1)((1-t)/(n-1))^a<\exp((1-a)h)$ 的 $t\in(1/n,1)$ 所成集合的长度。

证明先取得[全部极小值正坐标的统一下界](Full18Interior.lean)，再用[单个极值点的曲率判据](Full18Window.lean)完成[形状分类及逆命题](Full18Shape.lean)。这验证了第 26 项中熵有正下界时的定性极小值结论。质量公式使用积分，尚未给出 $b$ 的有效数值及熵趋零时的显式尺度。共 5 个证明模块和 [21 条声明](LowOrder18.tsv)，可用 `lake build LowOrder18` 和 `lake env lean LowOrder18Audit.lean` 复核。

## 固定维数下远离零的统一满支撑区间

固定任意正整数维数 $n$ 和 $\varepsilon>0$。[grow18_renyi_full](Grow18Renyi.lean) 证明存在 $b>1$，对所有 $1<a<b$ 和所有 $h\ge\varepsilon$，每一个全局极小值均有 $n$ 个正坐标。[grow18_full](Grow18Cuts.lean) 对宽度 $w\ge\varepsilon$ 下的熵极大值给出相同结论。这证明了第 43 项支撑分界增量在整个正宽度区间严格为正，包括右端点。在宽度有正下界时，对该维数所有支撑指标还有统一正下界。此处未给出 $b$ 的数值，也未证明有限单调分段。

[任意维扰动](Grow18Improve.lean)在缺少正坐标且并非单点分布时，严格提高 Shannon 熵并降低宽度。[参数选择](Grow18Balance.lean)涵盖正质量相等、一阶收益消失的情况。再用幂和在阶数 1 的统一切线估计和紧性取得公共区间。共 11 个证明模块和 [40 条声明](FullSupport18.tsv)，可用 `lake build FullSupport18` 和 `lake env lean FullSupport18Audit.lean` 复核。

## 统一支撑分界严格大于 1

[seed18_cutoff](Seed18Positive.lean) 将统一分界的范围强化为 $1<c<2-4/(3\sqrt{3})$。当阶数 $a>1$ 充分接近 1 时，取 $(2/3,1/3,0)$ 在该阶的 Rényi 熵。虽然两个正坐标已经可行，但三维的**每一个全局极小值**都有三个正坐标。[质量扰动](Seed18Mass.lean)严格提高 Shannon 熵。[对偶比较](Seed18Cost.lean)同时严格降低宽度。幂和在阶数 1 的右导数把严格比较传递给邻近的 Rényi 阶数。此结果尚未给出超出 1 的具体数值下界。

本组有 6 个证明文件和 [22 条声明](SupportSeed18.tsv)，可用 `lake build SupportSeed18` 和 `lake env lean SupportSeed18Audit.lean` 复核。

## 定理 198 的端点整数残差

[Grid17Joined](Grid17Joined.lean) 已无条件证明 `grid17_rows`。115 行共 20,539 个节点，两个端点对应 **41,078 项整数残差检验**，包括所用整次方根的整数包围条件。[审计清单](EndpointRows18.tsv)收录 4,255 条逐行声明和 3 条合并声明，可用 `lake build EndpointRows18` 和 `lake env lean EndpointRows18Audit.lean` 复核。

**剩余条件**为 `Bound17Values grid17Vector`。[grid17_rounding 和 grid17_interval](Grid17Joined.lean)需要它来确认表中各值与实数函数的关系。尚须验证分布函数样值、六组向量与点积等环节，才能无条件得到整个区域的严格正性和定理 198 的排除结论。

## 最小可行支撑数的统一分界

[cut18_exact](Cut18Exact.lean) 同时量化所有正整数维数、可行熵和全部全局极小值。对阶数 $a>1$，所有极小值都恰有 $\lceil e^h\rceil$ 个正坐标，当且仅当 $a>c$。其中 $1\le c<2-4/(3\sqrt3)$，且 $c$ 是所有支撑分界值中实际取到的最大值。存在一个固定的 $j\ge2$，使得每个 $1<a\le c$ 在同一个维数 $j+1$ 中都有某个 $0<h\le\log j$，全支撑解和支撑数至多为 $j$ 的解同时最优。这里的熵水平可随阶数改变。该条件只涉及支撑数，不判定同一支撑数内的形状，也不判定支撑数随熵变化时是否下降。

[有限维误差界](Cut18Tail.lean)对所有 $d\ge6$ 和全部允许的宽度成立。存在维数不超过 $d$ 的相邻支撑分界，其与全局最大分界的差严格小于 $9/(2\log d-\log(4\pi\log d))$。[积分截断公式](Cut18Sharp.lean)给出 $2\le k<n$ 的统一最短非负积分上限 $c-1$，从而证明[原稿所用上限](Cut18Bound.lean)足够。此处未算出 $c$ 和取到它的维数。

本组共 8 个证明文件、[32 条声明](CutUniform18.tsv)。可用 `lake build CutUniform18` 和 `lake env lean CutUniform18Audit.lean` 复核。

## 定理 198 的定量端点比较

[幂差比较](Diagonal17Barrier.lean)允许两个幂差的系数为任意实数。在概率次序、正权重及对数斜率条件下，只要同一线性组合在两端都严格低于对角核函数，中间各阶也严格低于它。对高斯核 $K$，[d17_dyadic](Diagonal17Dyadic.lean) 无需数值前提。对任意正间隙和 $0<r\le1/2$，若 $K(x,y,r)$ 和 $K(x,y,2r)$ 都大于 $M\ge0$，则整个 $[r,2r]$ 上都有 $K(x,y,t)>M/2$。

在 $0<x\le23/12$、$0<y\le4$、$x+y<4$ 上，令 $R=K(x,y,t)/[xy(x+y)]^2$。**下列数值界保留 D17Rounding 前提**。

* [两次插值](Diagonal17Margin.lean)给出 $R(x,y,1/8),R(x,y,1/4)>3.7\cdot10^{-7}$。
* [统一下界](Diagonal17Quantitative.lean)给出每个 $1/8\le t\le1/4$ 上 $R>1.85\cdot10^{-7}$。

去掉前提仍需核验四组数值条件。未归一化的下界含因子 $[xy(x+y)]^2$，趋近并列时可以趋于零。本批构建目标为 `lake build DiagonalMargin17`，含四个证明模块、[13 条声明](DiagonalMargin17.tsv)和[公理审计入口](DiagonalMargin17Audit.lean)。

## 任意有限维极大值的首次完整层与永久停止层

取 $n\ge1$、$\alpha>1$、$0<h<\log n$。对每一行使用左闭右开分格 $[j/d,(j+1)/d)$。[边界检验](Upper17Pick.lean) 优先保留正角度的最优左端点，否则用开区间内的积分检验选取。[Upper17Length](Upper17Length.lean) 定义仅由输入确定的长度 $L$。新的充分停止层为

$$D=\left\lceil\frac{1}{2L}\right\rceil=\left\lceil\frac{d_0}{2}\right\rceil.$$

[upper17_disjoint](Upper17Tight.lean) 证明每个 $d\ge D$ 均能找全解。令 $N_d$ 表示第 $d$ 层展开全部置换并去重后的分布数。每层列出的分布均为真解，因此[计数判据](Upper17Roster.lean)证明完整恢复等价于 $N_d=N_D$。

* [首次完整层](Upper17First.lean)是 $1\le d\le D$ 中满足 $N_d=N_D$ 的最小整数。
* [永久停止层](Upper17Stable.lean)等于 $1\le d\le D$ 中满足 $N_d\ne N_D$ 的最大整数加一。若无这样的整数，最大值按零计算。

两个层数分别满足相应的最小性，不需要各层嵌套。首次完整层 $d$ 在置换前的代表数至多为 $2(\lceil e^h\rceil-1)d$。公式使用精确定积分与实数判等，尚无经证明的浮点停止算法。[解集有限性](Upper17Finite.lean)还覆盖熵端点与不可行输入。

构建目标为 `lake build UpperStopping17`，含 7 个证明模块、[25 条声明](UpperStopping17.tsv)和[公理审计](UpperStopping17Audit.lean)。

## 1,792 个高斯权重的完整核验

[weight17_error](Weight17Actual.lean) 无条件证明 28 × 64 个实际权重的绝对误差全部不超过 $10^{-36}$。七个数值模块由内核检查 224 个分块，每块八个权重，再合并为 28 行。每个权重都需要计算两次 672 步递推。[整数检验](Fx17Nat.lean) 拒绝任何中途归零的计算。

[weight17_interval 和 weight17_exclude](Weight17Actual.lean) 中的定理 198 尚有四组实际数值条件，分别是端点残差、点积、六组编码向量与同一份权重及分布函数样值的对应、124,416 个直接分布函数样值。全量空目录重建单独统计。

构建目标为 `lake build DiagonalWeights17`，含 8 个证明模块、[259 条声明](DiagonalWeights17.tsv)和[公理审计](DiagonalWeights17Audit.lean)，重建该目标时会实际核验全部权重。

## 按块核验整数编码

[Chunk17Split](Chunk17Split.lean) 证明了如何用 28 个各含 64 个系数的块还原以 $2^{384}$ 为底的整数。逆向编码采用相反的块序。[Chunk17Vector](Chunk17Vector.lean) 证明，只要另有严格大小界排除额外高位，所有分块检验就足以确定完整编码。每条向量可拆成四组，每组七块。

构建目标为 `lake build DiagonalBlocks17`，含 2 个证明模块、[10 条声明](DiagonalBlocks17.tsv)及[公理审计](DiagonalBlocks17Audit.lean)。本批证明的是分块方法。1,136 个实际编码与样值向量的对应仍在核验。定理 198 仍依赖下文的五组数值条件。

## 在 Lean 内核中检验高斯样值的定点算法

[fx17_interval](Fx17Final.lean) 用整数检验代替两组有理数取值条件，涉及 1,792 个权重和 124,416 个分布函数值。五组前提均可用整数算术核验。**定理 198 两端的全域证明仍需整表通过。** 本批证明了算法的正确性，实际整表计算另行进行。

[Fx17Nat](Fx17Nat.lean) 进行 672 步递推，采用 $10^{180}$ 的比例和正偏置。中途出现零状态就向后传递失败，最终值为正可排除任何一步的自然数减法截断。每步误差至多为三个单位。[按指数级数加权](Fx17Series.lean)后，[还原比例的总误差](Fx17Bound.lean)不超过 $3e^{200}/10^{180}\le10^{-80}$。由此得到[两个多项式](Fx17Cdf.lean)的计算误差不超过 $10^{-75}$，[斜率](Fx17Slope.lean)的计算误差不超过 $10^{-70}$。整数比较允许的取值误差为 $3/(5\cdot10^{36})$。

构建目标为 `lake build DiagonalInteger17`，含 11 个证明模块、[35 条声明](DiagonalInteger17.tsv)及[公理审计](DiagonalInteger17Audit.lean)。实际数值核验和全量空目录重建分别统计。

## 合并相同的高斯自变量

[Fold17Join](Fold17Join.lean) 把区间编号 $k$ 和带符号的平移量 $m$ 合成 $c=2592-192k-m$。所有实际使用的 $c$ 都不能被四整除。[平移与反射](Fold17Table.lean) 合并重复自变量，[尾界](Fold17Tail.lean) 保证左侧远端可以直接使用零编码。只需保留小于 2,592 且不是四的倍数的 1,944 个正整数，共 $1944\times64=124416$ 个分布函数值。

[fold17_rounding](Fold17Join.lean) 有明确前提。缩小后的表仍须通过有理数检验，并重建全部编码向量。权重、点积、端点残差三组核验要求不变。构建目标为 `lake build DiagonalFold17`，含 3 个证明模块、[10 条声明](DiagonalFold17.tsv)及[公理审计](DiagonalFold17Audit.lean)。

## 对角检验的有限算术判据

[rat17_interval 和 rat17_exclude](Rat17Final.lean) 将解析取值前提化为五个有限算术条件。[两个高斯多项式](Rat17Gauss.lean)各取 672 项，使用[小数点后 60 位的有理常数](Rat17Constant.lean)。在 $|x|\le20$ 上，两个绝对误差均不超过 $10^{-57}$。在 $|t|\le14$ 上，由[分母下界](Rat17Ratio.lean)和[消去恒等式](Rat17Weight.lean)得到权重误差上界 $10^{-54}$。[Rat17Cast](Rat17Cast.lean) 将结果转为有理数检验。

**定理 198 仍有前提。** 待核验的五组条件分别是两端整数残差 `Bound17Rows`、编码点积 `Word17Rows`、编码整数与样值表的一致性 `Word17Binding`、权重 `Rat17Weights` 和平移分布函数样值 `Rat17Columns`。有理数检验容差为 $3/(4\cdot10^{36})$。外部复算没有替代 Lean 对这些前提的验证。

构建目标为 `lake build DiagonalRational17`，含 8 个证明模块、[28 条声明](DiagonalRational17.tsv)和[公理审计](DiagonalRational17Audit.lean)。全量空目录重建独立统计。

## 用反射公式减少一半高斯样值核验

[half17_rounding](Half17Fill.lean) 只需直接估计前 14 个求积区间的分布函数值。利用 $\Phi(-x)=1-\Phi(x)$、节点对称性和正负平移配对重建其余 14 个区间。剩余 772,352 个分布函数值和 1,792 个权重需要直接核验。[Word17Connect](Word17Connect.lean) 要求六组编码整数全部使用这同一份样值。

整表数值前提尚待证明。构建目标为 `lake build DiagonalMirror17`，含 4 个证明模块、[15 条声明](DiagonalMirror17.tsv)和[公理审计](DiagonalMirror17Audit.lean)。

## 61,617 个有限和的整数点积判据

[dot17_rounding](Dot17Table.lean) 将有限和部分分成 1,792 个权重的误差界、单变量高斯分布函数值的误差界和 61,617 个整数点积。三个矩阵共用 862 个不同平移量，共需核验 1,544,704 个分布函数样值。取 $10^{36}$ 为定点比例时，[单项误差上界](Dot17Error.lean)为 $41\times10^{-36}$。

[pack17_rounding](Pack17Grid.lean) 还提供一种等价的点积核验方法。把加权的第一个向量和第二个向量按相反顺序编码，采用 $2^{384}$ 进制，取乘积的指定数位即可恢复精确点积。[进位界](Pack17Split.lean) 覆盖全部 1,792 项。编码整数必须与同一份单变量表逐一对应。

**定理 198 仍有前提。** 通用误差传递和数位提取定理已在 Lean 中证明。整表的实际数值及其与解析函数的联系尚待核定。下文按阶段记录证明经过。构建目标为 `lake build DiagonalProducts17`，含 7 个证明模块、[16 条声明](DiagonalProducts17.tsv)及[公理审计](DiagonalProducts17Audit.lean)。独立全量重建仍在运行。

## 定理 198 的舍入误差已拆成两项独立核验

[bound17_rounding](Bound17Grid.lean) 证明，同一份三元组表满足以下两项条件，即可推出 `D17Rounding`。

* `Bound17Rows` 要求在每个节点给定三个导数区间后，通过[整数运算](Bound17Core.lean)核对两个端点的目标编码。该计算允许平移坐标有正有负。
* `Bound17Values` 要求 61,617 个有限和的编码误差均不超过 $1.5\times10^{-28}$。[bound17_box](Bound17Box.lean) 把此误差与求积误差相加，给出实际导数半径 $2\times10^{-28}$ 的包围区间。

这两项条件足以推出整个三角形及 $1/8\le t\le1/4$ 上的严格正性。**这两个整表前提尚未在 Lean 中闭合。** 外部区间复算仅供交叉检查。构建目标为 `lake build DiagonalTransfer17`，含 7 个证明模块、[11 条声明](DiagonalTransfer17.tsv)及其[公理审计](DiagonalTransfer17Audit.lean)。

## 三个导数积分已有统一的有限求积误差界

[quad17_approx 和 quad17_profile](Quad17Final.lean) 对每一对实数平移量证明了 $10^{-30}$ 的绝对误差界，不依赖网格舍入假设。对角判据所需的三个导数都适用。

将 $[-14,14]$ 分成 28 个单位区间，每段使用同一组 [64 个有理节点和权重](Quad17Data.lean)。Lean 内核通过整数运算确认 0 到 127 次的各阶矩误差不超过 $10^{-40}$。[复平面水平带内的相对下界](Quad17Strip.lean) 排除了分母零点。[柯西估计](Quad17Series.lean) 和[误差传递](Quad17Transfer.lean) 给出每段 $10^{-32}$ 的误差界，[两端尾部](Quad17Tail.lean)合计至多 $3\times10^{-40}$。

每次求积共 1,792 项，仍需包围实际的高斯密度和分布函数值。定理 198 的整张对角表舍入误差尚未完成核验。本批包含 11 个证明模块、[39 条命名声明](ProfileQuadrature17.tsv)和[公理审计](ProfileQuadrature17Audit.lean)，构建目标为 `lake build ProfileQuadrature17`。全量独立重建仍在运行。

## 论文条目与形式化结果的对应

[任意有限维极大值解集的有限性](Upper17Finite.lean)和[精确停止层数](Upper17Final.lean)已无额外解析前提。[定理 198](D17Reduction.lean) 仍需证明对角检验新表的实数误差界。下文按时间倒序保留各阶段记录。

[Paper17Faces](Paper17Faces.lean) 用同一个更强的固定支撑面结论，覆盖综合稿引理 44、45、51、113 和定理 170。三个严格有序的活跃偏移量对应三个严格有序的概率，因此不能产生约束局部极小值。三个偏移量为 $x,0,-y$，中间一组重数为任意正整数时，平移后正是代码使用的 $0,-x,-(x+y)$。该证明适用于所有正间隙和所有 $\alpha>1$。定理 170 也不需要支撑数下界。这一对应没有逐行复验原稿旧数值论证。

本批有[三条命名声明](FaceExclusions17.tsv)和[公理审计](FaceExclusions17Audit.lean)，构建目标为 `lake build FaceExclusions17`。综合稿 215 项中，已完整对照 21 项，部分对应 44 项，未核定 150 项，尚有 194 项未完整核定。全量空目录重建仍在运行。

## 任意有限维的全局极大值解集有限，停止层数由输入决定

[upper17_finite](Upper17Finite.lean) 已证明，对任意正整数维数、$\alpha>1$ 和实数熵水平，含全部并列与坐标置换的全局极大值解集有限。不可行时解集为空。上一批留下的正则性和三维两项条件现已消去。

在 $0<h<\log n$ 时，令 $H_r(a,b)$ 为[三值行开区间上的正深度检验](Upper17Split.lean)。下列长度均限于 $(0,1)$。对给定 $s$，先取满足 $H_r(a,b)$ 且 $H_r(b,\min(1,a+s))$ 的 $b$ 的长度，再取该长度为正的 $a$ 的长度。若有一行的外层长度为正，记 $B(s)$ 成立。[upper17_detect](Upper17Detect.lean) 证明这恰好检出同行一对距离小于 $s$ 的不同获胜角度。

取 $L$ 为使 $B(2t)$ 不成立的 $t$ 的长度，$d_0=\lceil 1/L\rceil$。[upper17_length](Upper17Length.lean) 给出 $2L=\Delta$。[upper17_all、upper17_list](Upper17Final.lean) 证明 $L>0$，每层 $d\ge d_0$ 都取全所有解。第 $d_0$ 层在置换前至多 $2(\lceil e^h\rceil-1)d_0$ 项。公式只依赖 $(n,\alpha,h)$，含定积分和精确实数比较。没有证明这是最早的停止层，也没有将积分是否为零的判断替换成浮点算法。

[平移高斯分布函数的解析性](Upper17Shift.lean)导出[概率幂和与宽度的解析性](Upper17Analytic.lean)。[径向偏导严格为正](Upper17Radial.lean)也覆盖两处重合点。若同一行有无穷多个获胜角度，解析延拓将迫使两端重合后进入中间的块都是单点，故只能是三维。此时两个端点都达到最大值，与[三维内部严格比较](Upper17Three.lean)矛盾。

该结果没有界定所有非获胜驻点的根数，定理 20 仍有未核定内容。运行 `lake build UpperFinite17` 可重建 19 个证明模块和[审计文件](UpperFinite17Audit.lean)。[索引](UpperFinite17.tsv)含 61 个声明。全量空目录重建仍在继续。

## 极大值解集的有限性和停止层数

对 $\alpha>1$、$0<h<\log n$，去掉二值行中重复的角度表示。取每个三值行内不同获胜角度的距离，合并各行的这些距离，再加入常数 2，记下确界为 $\Delta$。[upper17_finite_iff、upper17_explicit](Upper17Stop.lean) 证明，含全部置换的极大值解集有限当且仅当 $\Delta>0$。若已证同行间距至少为 $\delta>0$，则每个 $d\ge\lceil2/\delta\rceil$ 的网格都取全解集。一般情形仍需确定间距。

[第一层即可取全](Upper17Region.lean)的范围包括 $n\le2$、$\alpha\ge2-4/(3\sqrt3)$、$n\ne3$ 且 $\alpha\ge1.23$，以及文中给出的高熵窗口。另有[大维数条件](Upper17Rank.lean) $n>N(U(\alpha-1))$ 和相应的初等上界。[熵端点](Upper17Edge.lean)另证有限。

[upper17_rigidity](Upper17Rigidity.lean) 在 [Upper17Smooth](Upper17Extend.lean) 指定的连续性、实解析性和径向偏导非零条件下证明，若一行含无穷多个获胜角度，则 $n=3$，三个重数均为 1。证明将等值曲线延拓过两处重合点。这一批尚未证明所有高斯行的上述条件，也没有排除三维余案。

运行 `lake build UpperAngles17`。[索引](UpperAngles17.tsv)和[审计](UpperAngles17Audit.lean)涵盖 13 个证明模块、40 个声明。

## 定理 198 已归约到 20,539 个网格点上的实数误差界

取 $V=xy(x+y)$。离开三条重合直线时，$Z_t=\mathtt{d16Kernel}(x,y,t)/V^2$。[d17_analytic](D17Analytic.lean) 已无条件证明 $t=1/8,1/4$ 插值所需的有界复解析延拓，包括[高斯二阶矩](D17Moment.lean)、[带符号间隙的导数公式](D17Trace.lean)和[复数模长界](D17Bound.lean)。

六组整数表的取值范围、横向与纵向相邻比较已由 Lean 内核核验。**仍须证明 41,078 个实数误差界**，即每个节点的真实 $Z_t$ 与对应整数除以 $10^{10}$ 后的差的绝对值不超过 $10^{-10}$。整数表检查不涵盖这一步。

在 [D17Rounding](D17Reduction.lean) 前提下，`d17_interval` 给出 $0<x\le23/12$、$0<y\le4$、$x+y<4$、$1/8\le t\le1/4$ 上的严格正性。`PriceSolution.d17_exclude` 随即仅用驻点和对角必要条件排除三标签。定理 198 继续按部分完成计。旧的逆 Hessian 及角向残差证书与这组新数值不同。

运行 `lake build DiagonalGrid17` 可重建本组 25 个证明模块和[审计文件](DiagonalGrid17Audit.lean)。[声明索引](DiagonalGrid17.tsv)含 185 项。全项目独立重建仍在进行。

## 第 71 项的支撑数和阶数限制都可去掉

[综合稿第 138 页](PowerBounds.pdf)的定理 71 要求两个统一门槛。旧版 [Selection.theorem71](List12Endpoint.lean) 已给出 $r_0=3$ 和 $\epsilon_0=1/37$，上版对照表漏记了这一点。

本次 [paper16_local、paper16_global 与 theorem71_uniform](Paper16Ends.lean) 证明了更强的结果。任意有限维、任意 $\alpha>1$ 下，排序后的全局极小分布或固定支撑面上的局部极小分布均属于 $P$ 或 $Q_r$，含末尾补零。$P$ 的正支撑数为 $\lceil e^h\rceil$，至多一个正坐标较小。严格的 $Q_r$ 分支有一个大坐标和 $r-1$ 个相等的小坐标。唯一性限于给定熵和指标的同一族，允许不同族并列。

执行 `lake build Ends16` 可重建[四项结论](Ends16.tsv)和[公理审计](Ends16Audit.lean)。综合稿 215 个编号中，已完整对照 16 项，部分对应 45 项，未核定 154 项，尚有 199 项未完全核定。本次新审计的 74 条 Lean 定理分属三个批次。独立重建包含 2,491 个证明模块和 55,195 条命名声明，仍在运行。

## 第 198 项已化为两项独立的二维严格正性问题

**仍属部分完成。** 本轮只用驻点及对角必要条件。正支撑大小为三，其余坐标允许为零。按概率递减顺序记相邻价格差为 $x,y$。[切空间证明](D16Single.lean)把对角条件化为单一方向 $(y/x,-1-y/x,1)$。[等价性证明](D16Fail.lean)保留等号情形。

[无条件的必要条件](D16Window.lean)表明，任何反例必须同时满足以下限制。

* $1.135<\alpha<2-4/(3\sqrt3)-4.5\cdot10^{-14}$，$h<\log3-0.00000036$。
* $0<x<16/9$，$y>0$，$0.006<x+y<4$。最小正质量超过 $0.001$，相邻概率比的自然对数分别小于 $2,6$。
* 在阶数偏移量 $t=1/8$ 和 $t=1/4$ 中，至少有一处对角检验的分子非正。

[端点保号定理](D16Kernel.lean)适用于整个正象限。[多项式等价式](D16Eighth.lean)把两个检验共用的非整数幂归结到三个正八次方根。输入的高斯积分及其导数仍需严格包围。

**尚缺的证明**是 `D16Check (1/8)` 和 `D16Check (1/4)` 在整个指定区域上的严格正性。最后的排除定理明确保留了这两个前提。第 180 项已核验的逆 Hessian 网格不能直接用于此处。

用 `lake build Diagonal16` 构建 17 个源模块及[审计入口](Diagonal16Audit.lean)。[50 项声明索引](Diagonal16.tsv)包含条件性结论。全库独立重建仍在进行。

## 任意有限维极大值的有限集合逼近

当 $\alpha>1$、$0<h<\log n$ 时，第 $d\ge1$ 层至多检查 $2(\lceil\exp h\rceil-1)d$ 个区间，计数在置换之前。相邻开区间相互重叠，以覆盖恰在内部分界点上的解。

* [逐区间证明](Upper16Cell.lean)保证每个保留的区间都给出一个真正的极大值。任一最优角度所在的同一重数行上，都能选到距离小于 $2/d$ 的最优角度。
* [集合等式](Upper16Limit.lean)表明，从任意层开始，取此后各层及其置换的并集再取闭包，恰好恢复全部极大值分布。
* [一致逼近与稳定性](Upper16Finite.lean)证明，当且仅当最优分布集合有限时，存在一层使此后每层都准确列出全部最优分布。

$2/d$ 是角度误差界。概率向量的一致逼近尚无显式速率，稳定性也没有给出停止层数。构造仍使用精确定积分和实数符号判断。这里没有主张一般参数下解集必然有限。

用 `lake build Upper16` 构建这五个源模块和[审计入口](Upper16Audit.lean)。[20 项声明索引](Upper16.tsv)列出逐项公理。全库独立空目录重建仍在进行。

## 任意有限维极小值的两值定理已经通过 Lean

对任何正整数维数和任意 Rényi 阶数 $\alpha>1$，给定熵的高斯宽度极小分布至多有**两种不同的正概率值**。同一支撑面、同一熵水平上的局部极小分布也满足这个结论。正坐标的个数仍可大于二。

[gaussian15_local 与 gaussian15_global](Fill15Final.lean) 的前提中已没有复解析延拓、数值证书或极值形状假设。证明使用内核核验的数值估计。

[综合稿第 330 页](PowerBounds.pdf)的两项结论合并为 [Selection.theorem180](Fill15Paper.lean)。第 352 页的定理 198 要求只用驻点条件和对角必要条件推出矛盾，仍列为部分完成。当前对照表按综合稿 215 项统计，完整对应 16 项，另有 199 项尚未全部核定。

### 证明链

1. [mid15_analytic](Mid15Closed.lean) 从高斯积分的复延拓和中点估计推出所需非零性、比值界与解析估计。
2. [tile15_complete](Tile15Complete.lean) 合并 23 组共 115 行。20,539 个节点各在 $t=1/16,1/4$ 检查一次，得到 41,078 项绝对误差不超过 $10^{-16}$ 的界。此前 11,904 项角向残差属于另一张表。
3. [gaussian15_triangle](Fill15Final.lean) 给出 $0<x\le23/12$、$0<y$、$x+y<4$、$1/16\le t\le1/4$ 上的严格正性。[gaussian15_arc](Fill15Strict.lean) 证明三维时开弧上任一点都严格劣于较优端点，覆盖 $0<h<\log3$，包括 $h=\log2$。
4. [gaussian15_middle](Fill15Strict.lean) 消去 $1.1\le\alpha\le1.25$ 的三个积分检验。[gaussian15_cell](Fill15Strict.lean) 将结论推广到阶数大于一的任意闭区间及所有符合条件的熵分段。

### 如何读出极值

- **极小值**　令 $B=\lceil e^h\rceil$，$D=\min(n,\mathrm{band15Cap}(\alpha,h))$。当 $h>0$ 时，[gaussian15_indices](Fill15Final.lean) 比较从 B 到 D 的全部[端点分数](List12Slot.lean)，保留每个并列最优支撑数。整数编号与置换轨道一一对应，零号只用来表示首个支撑数上可能存在的另一种方向。
- **极大值**　当 $0<h<\log n$ 时，[候选重数](Fill15Upper.lean) 至多有 $2(B-1)$ 组。每组由较大概率的重数 k 和中间概率的重数 l 决定，其中 $1\le k<B$、$l\in\{0,1\}$、$k+l<n$。较小概率的重数为 $n-k-l$。[积分公式](Fill15Top.lean) 给出极大值，获胜角度可以不唯一。
- **边界**　[gaussian15_endpoints](Fill15Selection.lean) 处理零熵和满熵，包括一维。零熵时为点质量，满熵时为均匀分布。两个边界上所有可行分布都同时达到极大值和极小值。

以上是严格的实数判据，仍需积分及实数比较。论文的其余命题和各维渐近分类需要分项核对。网格节点和辅助引理均不计作论文定理。

### 核验范围

运行 [README 所列命令](README.md#reproduce-this-result) 可检查 `Selection15` 目标。核心批次包括 13 个模块、[225 条命名声明](Selection15.tsv)。`Paper15` 另有 [4 条声明](Paper15.tsv)。批次审计只出现 `propext`、`Classical.choice`、`Quot.sound`。本次新网格全部在同一台设备计算。独立的全项目空目录重建和总审计仍在运行。

GitHub 公开代码检索还核对了 `gaussian15_global`、`mid15_analytic`、`Fill15Orbit`、`Orbit11Benchmark gaussianWidth` 等标识和相关主题词。在已检查的公开命中中未发现相同证明。索引、命名和可见性限制使检索无法保证首创性。

<details>
<summary>前期记录，按当时进度保留条件结论和分批计数</summary>

## 极小分布的整数编号

[Fill15Keys](Fill15Keys.lean) 将正编号解释为支撑数。对应分布为均匀分布或只有一个较大的正概率。零号专供首个可行支撑数 $B=\lceil e^h\rceil$ 上只有一个较小正概率的另一种分布。它只有在 $B\ge3$、$h<\log B$ 且支撑数 B 获胜时才有可能出现。

[Fill15Orbits](Fill15Orbits.lean) 给出编号个数上界。[Fill15Canon](Fill15Canon.lean) 证明不同编号不能靠坐标置换互相得到，并在网格的两项输入下证明每个极小分布有唯一编号。置换本身可以不唯一。

[第 105–109 行](Tile15Part21.lean) 使已合并节点达到 19,909 个。执行 `lake build OrbitCodes15` 可核查 9 个模块和 [200 条声明](OrbitCodes15.tsv)。

## 复解析延拓证明完成

[Selection.mid15_analytic](Mid15Closed.lean) 已无条件证明 `Node12Analytic`。在 [Gauss15Zone](Gauss15Zone.lean) 上，记 c 为 a、b、b−a 三个虚部的平方和除以六。复概率模长严格大于实部参数给出的概率乘 exp(c) 再除以 12。由此得到两条相邻复边权模长之和严格小于复概率模长的 320 倍。

[积分恒等式](Lift15Identity.lean) 将实轴上的平移公式延拓到复平面。[共同平移](Lift15Good.lean) 降低了三个平移量的平方和，再用[相位平衡](Phase15Balance.lean)和[中点估计](Mid15Bounds.lean)推出下界。这一步补齐了早期记录中的复边权假设。

[第 100–104 行](Tile15Part20.lean) 合并后达到 19,254 个节点。[有限端点表](Fill15Table.lean) 仍以延拓和全网格误差界为输入。运行 `lake build Continuation15` 可核对 16 个模块和 [226 条声明](Continuation15.tsv)。

## 复概率下界所需的两项估计

[Gauss15Compare](Gauss15Compare.lean) 给出了复边权与实概率之间的定量比较。设 c 等于 a、b、b−a 三个虚部的平方和除以六。只要复概率模长严格大于实部参数给出的概率乘 exp(c) 再除以 12，就能推出上一批的边权比值不等式。

[Shift15Hessian](Shift15Hessian.lean) 在任意实直线上证明了三点概率的对数中点不等式。[Phase15Base](Phase15Base.lean) 的标量余弦估计经过[截断高斯积分](Phase15Cdf.lean) 后继续成立。上述估计都独立于网格证明。

[第 090–094 行](Tile15Part18.lean) 和[第 095–099 行](Tile15Part19.lean) 合并后，累计覆盖 18,574 个节点，两个阶数共 37,148 项实数绝对误差界。运行 `lake build Midpoint15` 可复核 22 个新增模块及 [420 条声明](Midpoint15.tsv)。

## 实际高斯数据的复延拓

[Gauss15Pack](Gauss15Pack.lean) 核对了三种概率、三条边权及导数项与原实数公式的一致性。[Gauss15Jets](Gauss15Jets.lean) 在无零点条件下证明了三条等值线上的消去恒等式。在 [Gauss15Zone](Gauss15Zone.lean) 区域内，无条件得到[复边权模长至多 1](Gauss15Norm.lean) 和[复概率模长至多 2.8](Gauss15Mass.lean)。

令 P 为 `gauss15P`，E 为 `gauss15Edge`。[gauss15_analytic](Gauss15Close.lean) 将解析前提约化为该区域内的一条充分不等式，要求 |E(a,b)|+|E(b,a)| < 320|P(a,b)|。该不等式同时保证非零性与导数项的界。[Gauss15Ratio](Gauss15Ratio.lean) 仍是待证明的前提。全阶两值结论还需整个网格的实数误差证书。

[第 085–089 行](Tile15Part17.lean) 累计覆盖 17,139 个节点，两个阶数共 34,278 项实数界。新增 22 个模块和 [261 条命名声明](Gaussian15.tsv)，公理审计仅检出 `propext`、`Classical.choice`、`Quot.sound` 范围内的依赖。可运行 `lake build Gaussian15` 复核。

## 新网格第 025–084 行

本批次通过了第 025–084 行共 60 行的核验。每 5 行合为一组，从 [第 05 组](Tile15Part05.lean) 到 [第 16 组](Tile15Part16.lean)，新增 11,010 个节点。根据 [Node12Site](Node12Rows.lean) 的实际行长统计，累计覆盖 **16,384 / 20,539 个节点**，对应 **32,768 项**实数绝对误差界，每项均不超过 10⁻¹⁶。按本批次发布范围还差 4,155 个节点。整张表的输入数据与已证明的误差界分别统计。

运行 `lake build Rows15` 可复核本批新增的 72 个模块和 [2,244 条声明](Rows15.tsv)。公理审计只检出 `propext`、`Classical.choice`、`Quot.sound` 范围内的依赖。

## 每种最优支撑数对应的维数区间

对固定的 α > 1 和熵 h，[Class15All](Class15All.lean) 定义了独立于环境维数的有限上界 D。对表中每个可行支撑数 r，取首个代价严格低于 r 的下标 s。若没有这样的下标，则取 D+1。

[band15_support](Class15Stop.lean) 证明维数 n 中存在支撑数 r 的全局极小分布，当且仅当 r ≤ n 且 min(n,D) < s。因此 s ≤ r 时无解，r < s ≤ D 时恰为 r 至 s−1 维，s = D+1 时为所有 n ≥ r。相同代价的候选保留。[band15_law](Class15Stop.lean) 同时给出单个可行分布的等价判据。表中的实数代价仍须计算，[第三项](List12Cost.lean) 可能需要连续优化。

[复概率](Gauss15Jet.lean) 沿复直线的导数已验证。[连续对数和分数幂](Gauss15Branch.lean) 在径向路径无零点的前提下成立，并已证明与实数原式一致。目标复区域的无零性及定量估计仍须证明。

[第 020–024 行](Tile15Part04.lean) 合并后累计 5,374 个节点，两个阶数共 10,748 项实数界。本批增加 17 个模块及 [239 条命名声明](Dimension15.tsv)，复核命令为 `lake build Dimension15`。

## 低阶排除和三点例外出现的维数

[三十份标量证书](Triad12Closed.lean) 已合并。[低阶定理](Triad12WideClosed.lean) 与 [class15_window](Class15Closed.lean) 证明了任意正有限维、1 < α ≤ 1.135 时，固定支撑上的局部极小分布至多取两种不同的正概率值。允许相同正值出现在多个坐标。该证明独立于新网格。

仍须排除的情形必须同时满足下列条件。

* 正支撑恰有三点，且 1.135 < α < 2 − 4/(3√3) − 4.5 × 10⁻¹⁴。
* 二元分布 (4/5, 1/5) 的 α 阶 Rényi 熵 < h < log 3 − 3.6 × 10⁻⁷。
* 存在 0 < x ≤ 23/12、0 < y ≤ 4、0.006 < x+y < 4，使得 `hess12Test x y (α-1) ≤ 0`。

[窗口之外](Class15Closed.lean) 用有限端点表刻画全部全局极小分布，包括并列和坐标置换。[维数分类](Class15Size.lean) 证明，固定阶数与熵后，允许全局极小分布具有三种不同正值的维数集合只能是空集、从 3 到某个整数的闭区间，或所有不小于 3 的整数。[截断判据](Class15Cut.lean) 仍涉及三维连续参数检验。该结论没有证明例外实际存在。

[第 015–019 行](Tile15Part03.lean) 合并后，新网格累计 4,300 个节点，两端共 8,600 项实数界。新增 43 个模块及 [724 条声明](LowOrder15.tsv)，可运行 `lake build LowOrder15` 复核。仅使用 `propext`、`Classical.choice`、`Quot.sound` 范围内的公理。后续各节按时间从新到旧记录此前的核验范围。

## 复延拓的约化和第 010–014 行

[Ties15Triple](Ties15Triple.lean) 和 [Ties15Chart](Ties15Chart.lean) 证明了在给定正则性和消失条件时，三个三次因子可同时消去，包括三条直线的公共交点。[Data15](Tube15Data.lean) 还要求实际函数满足正则性、等值处的导数恒等式、实轴一致性和模长估计。[二阶矩判据](Tube15Apply.lean) 说明如何结合质量与边权估计控制分母。应用于实际高斯函数所需的条件仍有待逐项证明。

[第 010–014 行](Tile15Part02.lean) 新增 1,075 个节点。至此累计 3,225 个节点，两端共 6,450 个实数误差界。[低阶约化](Class15Bridge.lean) 在这一阶段仍以标量证书为前提。运行 `lake build Extension15` 可复核新增的 50 个模块及 [335 条声明](Extension15.tsv)，依赖公理均在 `propext`、`Classical.choice`、`Quot.sound` 范围内。

## 有限维分类和实数误差界

本批次以 Lean 4.16.0 严格编译，新增 149 个证明模块。逐条检查了 [1,040 条命名声明](Grid15.tsv)，公理并集仅含 `propext`、`Classical.choice` 和 `Quot.sound`。完整工程的空目录重建另行进行。本批核验复用已编译的固定版本依赖。

| 结论 | 适用范围与限制 |
| --- | --- |
| [最小值支撑下降](List12Raw.lean) | 任意正有限维和 α > 1。分别判断是否存在一对极小分布实现下降，以及是否存在两个熵值使两端的所有极小分布都实现下降。对每个中间支撑数做一次[积分判定](Orbit12Reverse.lean)。 |
| [最小分布](List12Decision.lean)与[最大分布](List12Finite.lean) | 给出包含并列解与坐标置换的等价条件。最小值仍须考虑三点例外，最大值仍有连续参数。尚无只用初等运算的完整算法。 |
| [单个节点](Ball12Node.lean)与[逐行推导](Ball12Cover.lean) | 由 160 项径向级数、π 的有理界、整数球运算及十六次幂夹逼，得到两个阶数上的实数绝对误差界。 |
| [第 000–004 行](Tile15Part00.lean)与[第 005–009 行](Tile15Part01.lean) | 2,150 个节点，4,300 个端点值。每个端点值与表中整数除以 10¹⁶ 的差的绝对值至多 10⁻¹⁶。 |
| [全域插值](Node12Final.lean)与[候选列表](Node12List.lean) | 是有前提的蕴含。完整表格包含 20,539 对整数。全网格实数夹逼与复解析延拓仍须另证。 |

### 复核本批源码

在已取得固定依赖的仓库根目录运行 `lake build Grid15`，再运行 `lake env lean -j2 -DwarningAsError=true Grid15Audit.lean`。用 [Grid15.tsv](Grid15.tsv) 核对声明、公理列表和源码行号。计数只涵盖此次新增的证明模块，不含生成的审计入口。之前的论文条目对照表保持原口径。

### 公开代码查重

排除本仓库，使用 GitHub 代码检索检查了 33 组表达式，含 `positiveMasses gaussianWidth`、`hess12Test`、`ball12Brackets`、`Node12Rounding` 和 `Chart12Extends`。宽泛关键词也会命中[模型坍塌综述](https://github.com/aidotse/deeper-research/blob/7b242cf91052071e3bd45813e702edb7ae5038b5/surveys/model-collapse.md)和[投影问题的文章](https://github.com/yeqkalx/jsp-000131-lean/blob/bda7b38ab24827aca2ae32d2c7616035538c45f0/paper/Powers.tex)。核对的命中中未发现同一套极值证明。检索受公开索引、结果上限和命名差异限制，不能据此断言首创。

</details>

## 先前的角向残差核验

本次完成角向网格的 **11,904 项残差** 和合并定理 [`Selection.cert8_closed`](Cert8Closed.lean)。[论文](PowerBounds.pdf)仍为部分形式化的研究预印本。仓库首页的 [论文对照表](README.md)另行统计。每个数值格点都服务于同一组证明，不能按论文定理计数。

### 角向结果

| 核验对象 | 已通过 | Lean 入口 |
| --- | ---: | --- |
| 角向节点残差 | 31 × 384 = 11,904 | [`cert8_all_residuals`](Cert8Residuals.lean) |
| 合并后的归一化系数下界 | 31 × 8,193 = 253,983 | [`cert8_closed`](Cert8Closed.lean) |
| 闭区间 [−3, 3] 上的网格检验 | 全区间 | [`cert8_grid_final`](Cert8Application.lean) |
| 有至少四个正坐标的 `PriceSolution` | α ≥ 1.23 | [`PriceSolution.cert8_at_most_two`](Cert8Application.lean) |

最后一项的结论是不同正概率值的数量至多为二。支撑数可以大于二。这里保留 `PriceSolution` 假设。第 180 项的低阶三点支撑情形和第 198 项的完整对角判据仍需进一步形式化。第 417–421 页的另一套数值计算见[更正说明](PREPRINT.md)。

## 如何核对证明

1. [第 0 列](Cert8FirstColumn.lean)使用单独的证明。第 1–383 列分别来自 [Cert8Node001.lean](Cert8Node001.lean) 至 [Cert8Node383.lean](Cert8Node383.lean)。列号从 0 起算，文件名的数字补足三位。每列有 55 个面板计算和 31 项标量检查。
2. [Cert8Fixed.lean](Cert8Fixed.lean) 中的 `cert8_evaluator` 将整数区间检验转成实数不等式。[Cert8TightNode](Cert8Original.lean) 断言每个角度上 `gridFixedTable` 与 `zoneCosFit` 的绝对差至多为 $10^{-35}$。[Cert8Residuals.lean](Cert8Residuals.lean) 将全部节点汇总为可直接引用的 `Selection.cert8_all_residuals : Cert8Tight`。
3. [合并定理](Cert8Closed.lean)通过 `cert8_coefficients_from_tail` 引入第 0 列及其余 383 列，得到 [zoneCoeff31](ZoneSelected.lean)。按 [ZoneRow](ZoneIndices.lean) 的定义，行号 0–30、系数下标 0–8192 的每个归一化系数都至少为 $10^{-18}$。
4. 第 32 行由 [ZoneReduced.lean](ZoneReduced.lean) 中的 `zone_actual_last` 解析处理。[两个应用](Cert8Application.lean)由此覆盖完整网格，并给出上述受限两值结论。

## 下载和重建

- [独立复算包](cert8-replay.zip)含 724 个 Lean 源文件、工具链与 Lake 配置、说明、公理记录和 SHA-256 清单。单独解压到空目录。复算包以合并定理和两条应用为终点。仓库另提供汇总引理 `cert8_all_residuals` 和可读数据表。
- [逐项残差区间](Cert8Residuals.tsv)为制表符分隔的文本，共 11,904 条数据。请保留长整数的全部位数，避免电子表格自动舍入。
- [公理依赖](Cert8Audit.tsv)列出本次核对的最终声明。声明均位于 `Selection` 命名空间。

仓库根目录保留原来的默认目标 `Audit`，另设 `Angular` 目标。使用 Lean 4.16.0 和 [lakefile.toml](lakefile.toml) 固定的 mathlib 版本。在干净的仓库副本中运行以下命令。完整编译计算量较大，应根据可用内存控制并发。

```sh
lake update
lake exe cache get
lake build Angular
lake env lean -DwarningAsError=true Cert8Closed.lean
lake env lean -DwarningAsError=true Cert8Residuals.lean
lake env lean -DwarningAsError=true Cert8Application.lean
```

若只使用独立复算包，按包内说明运行 `lake build`。不要将复算包中的配置覆盖到仓库根目录。

## 数据表对应的量

令 $i=0,\ldots,30$，$j=0,\ldots,383$，$\theta_j=(2j+1)\pi/768$。第 $j$ 列第 $i$ 行的带符号残差取网格值减去余弦拟合值，方向与 [Cert8TightNode](Cert8Original.lean) 一致。

表中列依次为列号 `column_j`、行号 `row_i`、整数下端点 `lower_times_10pow100` 和整数上端点 `upper_times_10pow100`。端点乘以 $10^{-100}$ 即为实数区间。具体地，设网格值和有理近似的整数区间分别为 $[l,r]$ 和 $[x,z]$，导出的区间是 $[l-z-1,r-x+1]$。两端各放宽一个单位，覆盖 [cert8_rational](Cert8Rational.lean) 给出的 $10^{-110}$ 余弦拟合近似误差。

[导出程序](export_cert8.py)使用 Python 3.11 或更高版本的标准库。它重算各列的面板数据，与 Lean 源码逐项比对，并检查表格能否逐字节复现。表中的具体端点属于外部导出结果。Lean 直接从源码证明统一上界，证明过程不读取 TSV 或 Python 输出。

```sh
python -B export_cert8.py
```

## 核验方式与边界

第 0、1 列沿用已核验的基线。第 2–325 列在主设备编译，第 326–383 列在同一所有者控制的第二台 Windows x64 设备编译。主设备重新生成这 58 列源码，重放 1,798 项整数检查，比对输入、工具链和文件摘要，导入编译结果并核对定理类型与公理依赖。最后在主设备编译合并定理和应用声明。第二台机器完成的 58 列没有在主设备重复编译。

这是一次分批核验。全项目空目录重建仍在进行。未发布私有编译对象、交接包、设备路径或个人日志。只需公开源码和固定外部依赖即可独立重建。

| 文件 | SHA-256 |
| --- | --- |
| `Cert8Closed.lean` | `8824cfe22ea1e21569992e16fcb88c7383870d4493411c8f57d1bdb2712deffe` |
| `Cert8Residuals.tsv` | `0e21a43f1674256878f8c2c7fccbc667c0b7bd786c9527ee107636678f82124a` |
| `cert8-replay.zip` | `7e604705d47d4f9fd7550c5c66d6ac9cf84f6560efef4351f107de2aa18dfc5a` |
