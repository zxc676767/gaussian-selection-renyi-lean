# Gaussian selection and Rényi entropy in Lean

> **Research preprint · Partial Lean formalization**  
> [Read the 421-page manuscript](PowerBounds.pdf) · [Scope and limitations](PREPRINT.md)  
> Only selected results have been verified. The full text has not undergone peer review.  
> **研究预印本，尚未完全形式化。** 下表列出已逐项对照的结果。全文仍需独立审查。

**Correction to Theorem 198.** The estimate marked on p. 355 fails arithmetically. Pages 417–418 replace it, and pp. 419–421 give a second calculation. The [replay package](three-label-replay.zip) checks the two computations externally and the resulting integer comparisons in Lean. That archive documents the older calculation. The separate grid with verified numerical and analytic bounds establishes Theorem 180 under the stronger local minimum hypothesis. [Theorem 198](Diagonal17Conclusion.lean) now follows from a separate diagonal grid and real error proof.

## Beyond the uniqueness clause of Theorem 25 · all ternary orders

For n = 3, **every α > 1 and every feasible h** give [one maximizing law up to permutation](Run18ThreeLevelResult.lean). More strongly, [the width is strictly quasiconcave](Run18ThreeLevelStrict.lean) in the leading probability on the sorted entropy level. The proof fills [every intermediate leading mass](Run18ThreeLevelInterpolate.lean) and rules out a minimum in the interior of any subinterval using the local exclusion of Theorem 180. This uses the existing certified analytic and numerical lemmas. The endpoint sign test and the higher-dimensional clauses are separate.

[18 theorems](ThreeLevel18.tsv) · [audit](ThreeLevel18Audit.lean). Run `lake build ThreeLevel18` and `lake env lean ThreeLevel18Audit.lean`.

## A bound on ties from Theorem 24

For a valid three-level row with N distinct stationary angles, [at most ⌈N/2⌉ angles can win](Run18PhaseHalfResult.lean). This applies on either path and excludes permutations from the count. A stationary angle must [intervene between equal-width levels](Run18PhaseHalfBetween.lean). Pairing consecutive ranks then gives the bound. This does not bound N independently of the input.

[10 theorems](PhaseHalf18.tsv) · [audit](PhaseHalf18Audit.lean). Run `lake build PhaseHalf18` and `lake env lean PhaseHalf18Audit.lean`.

## Theorem 24 in progress · a local criterion for absolute convergence

On a low-entropy row let Z = F/F′. It is [analytic with 0 < Z(u) ≤ 3u](Run18PhaseInversePos.lean) on the explicit initial interval and extends continuously at zero. The [ordinary integral identities](Run18PhaseInverseResult.lean) are equivalent to absolute integrability of Z′ on any one prefix strictly inside this interval. The estimate for Z alone does not prove the derivative condition.

[4 theorems](PhaseInverse18.tsv) · [audit](PhaseInverse18Audit.lean). Run `lake build PhaseInverse18` and `lake env lean PhaseInverse18Audit.lean`.

## Theorem 24 in progress · reduction to a single convergence question

The [arctangent correction](Run18PhaseAbsWeight.lean) is absolutely integrable for every C¹ weight, including at the singular endpoint. The [whole family of ordinary integral identities](Run18PhaseAbsResult.lean) on an admissible row is equivalent to absolute integrability of its unweighted phase at low entropy. This proves the reduction. The remaining scalar condition is open in Lean.

[7 theorems](PhaseAbs18.tsv) · [audit](PhaseAbs18Audit.lean). Run `lake build PhaseAbs18` and `lake env lean PhaseAbs18Audit.lean`.

## Theorem 24 in progress · absolute integrability of the width derivative

[The width derivative](Run18PhaseVarResult.lean) is absolutely integrable on the full unit interval. The integral is the difference of the actual vertex widths. At low entropy the [absolute integral on every prefix](Run18PhaseVarWidth.lean) up to the explicit cutoff equals its width increment, including at the uniform anchor. The phase density requires a separate argument.

[8 theorems](PhaseVar18.tsv) · [audit](PhaseVar18Audit.lean). Run `lake build PhaseVar18` and `lake env lean PhaseVar18Audit.lean`.

## Theorem 24 in progress · strict order from the residual

[Strict monotonicity](Run18PhaseOrderResult.lean) holds on every interval with constant nonzero residual sign. In particular the low-entropy track increases on an explicit initial interval. A [two-angle inequality](Run18PhaseOrderRise.lean) follows from Gaussian duality and the convex entropy tangent. It also gives [endpoint comparisons](Run18PhaseOrderSegments.lean) under a sign condition on a half-open interval.

[9 theorems](PhaseOrder18.tsv) · [audit](PhaseOrder18Audit.lean). Run `lake build PhaseOrder18` and `lake env lean PhaseOrder18Audit.lean`.

## Theorem 24 in progress · removable values at stationary angles

[Continuous representatives](Run18PhaseRemoveResult.lean) of both densities exist on the open arc. At an interior zero of multiplicity r their exact values are 1/(πr) and g(w)/(πr). The [reciprocal logarithmic derivative](Run18PhaseRemoveInvert.lean) has slope 1/r there. The [stationary derivative](Run18PhaseRemoveCritical.lean) of width vanishes, removing the jump for every C¹ weight. This concerns interior points only.

[11 theorems](PhaseRemove18.tsv) · [audit](PhaseRemove18Audit.lean). Run `lake build PhaseRemove18` and `lake env lean PhaseRemove18Audit.lean`.

## Theorem 24 in progress · direct decisions by improper integrals

[Direct classification](Run18PhaseExactResult.lean) recovers all labelled maximizing and minimizing laws, the winning patterns, the count of winning angles at every valid label, and all support sizes. It uses [an improper count](Run18PhaseExactAngles.lean) for the ordered coordinates and [improper weighted moments](Run18PhaseExactMoment.lean) for the sign tests. These exact real expressions include ties. The singular left endpoint still needs a proof of absolute convergence.

[15 theorems](PhaseExact18.tsv) · [audit](PhaseExact18Audit.lean). Run `lake build PhaseExact18` and `lake env lean PhaseExact18Audit.lean`.

## Theorem 24 in progress · weighted trace at the singular vertex

[The weighted trace](Run18PhaseTraceResult.lean) now has the stated improper limit for every C¹ test and at every admissible entropy. The proof identifies [the limiting probability vector](Run18PhaseVertexConverge.lean) in its original dimension and [its Gaussian width](Run18PhaseVertexResult.lean), including the uniform case. The trace equals the finite stationary sum and the certified fixed-cut calculation. Absolute convergence of the singular phase kernel remains open in this development.

[16 theorems](PhaseTrace18.tsv) · [audit](PhaseTrace18Audit.lean). Run `lake build PhaseTrace18` and `lake env lean PhaseTrace18Audit.lean`.

## Theorem 24 in progress · unrounded improper phase count

For every admissible row, [the phase integral from a positive endpoint to one, minus one](Run18PhaseLimitResult.lean), tends to the number of distinct interior stationary angles as the endpoint decreases to zero. In the low-entropy and anchor cases [the logarithmic derivative is at least 1/(3u)](Run18PhaseSlopeResult.lean) on an explicit interval. This proves the improper limit. Absolute convergence at a singular endpoint and the full weighted formula remain separate questions.

[18 theorems](PhaseLimit18.tsv) · [audit](PhaseLimit18Audit.lean). Run `lake build PhaseLimit18` and `lake env lean PhaseLimit18Audit.lean`.

## Theorem 183 · an all-dimensional integer test

[The combined theorem](Run18OrderFinalResult.lean) proves the interval criterion, including empty data and edge minimizers, the maximum direct drop over all orders, its indicator sum and the bisection bound using the actual iterated integrals. For `1 ≤ D ≤ n−2`, the [pair scan](Run18OrderScanResult.lean) takes exactly `n−D−1` additions and `2(n−D−2)` comparisons after the input costs are available. The theorem counts exact operations. Evaluation of an integral and exact comparison of real numbers may themselves be expensive.

[13 theorems](OrderFinal18.tsv) · [audit](OrderFinal18Audit.lean). Run `lake build OrderFinal18` and `lake env lean OrderFinal18Audit.lean`.

## Theorem 183 in progress · actual nested minima and iterated quadrature

[The literal area test](Run18OrderMinResult.lean) uses the minimum over admissible pairs inside the minimum on the closed rectangle. Both minima are attained for nonempty data. An empty pair set gives zero area. [Iterated quadrature](Run18OrderQuadResult.lean) computes the minimum clipped at one on a nondegenerate rectangle, even for a unique corner minimizer. This justifies the zero test without finding its minimizers.

[19 theorems](OrderQuad18.tsv) · [audit](OrderQuad18Audit.lean). Run `lake build OrderQuad18` and `lake env lean OrderQuad18Audit.lean`.

## Theorem 183 in progress · the largest direct decrease in every finite dimension

[The all-order integral](Run18OrderAggregateResult.lean) detects an event even at the upper endpoint. [The universal maximum](Run18OrderDropResult.lean) is the sum of positive-area indicators. A proposed value admits an exact two-threshold check, including zero. [Binary search](Run18OrderBisResult.lean) uses at most `Nat.clog 2 (n-1)` distinct admissible queries, with an explicit history. These results use the zero-witness form. The literal minima and the operation count for the inner test are separate steps.

[17 theorems](OrderBis18.tsv) · [audit](OrderBis18Audit.lean). Run `lake build OrderBis18` and `lake env lean OrderBis18Audit.lean`.

## Theorem 183 in progress · area of an interval event

[The double integral](Run18OrderHitResult.lean) is positive exactly when some order in the specified closed interval realizes a direct transition in the given set of ordered pairs. [Compact projection](Run18OrderHitCompact.lean) gives Borel measurability. [The integral identity](Run18OrderHitIntegral.lean) uses the genuine two-dimensional volume. The event uses a zero witness, with nested minima and all-order tests tracked separately.

[16 theorems](OrderHit18.tsv) · [audit](OrderHit18Audit.lean). Run `lake build OrderHit18` and `lake env lean OrderHit18Audit.lean`.

## Toward Theorem 183 · moving intervals and actual deficits

[The integrated deficit](Run18OrderAreaResult.lean) is jointly continuous in both endpoints and the positive order increment. [Pointwise continuity in order](Run18OrderCostResult.lean) includes every entropy anchor. [Two zero integrals](Run18OrderSidesForce.lean) force the actual adjacent sizes. Conversely a direct transition yields [an open rectangle](Run18OrderSidesResult.lean) with a single fixed witness. This covers the local argument for the area criterion.

[23 theorems](Order18.tsv) · [audit](Order18Audit.lean). Run `lake build Order18` and `lake env lean Order18Audit.lean`.

## Corollary 181 and Theorem 176 · complete endpoint comparisons

[Corollary 181](Run18MassPhaseResult.lean) gives all sorted minimizers and their sizes at every interior entropy and every order above one. [The finite list](Run18MassListRows.lean) uses one right mass at each feasible size and the left mass at the first size. [The test](Run18MassBridgeChoice.lean) keeps all ties and the set of sorted laws removes duplicates. The weighted jump starts at size two. [Theorem 176](Run18MassFloorResult.lean) also follows from the rule with any starting dimension up to the ambient one. The smaller problem contributes its minimum and every tied size. Above its entropy anchor the sum starts at the next size. Both results use exact real integrals and comparisons.

[40 theorems](Mass18.tsv) · [audit](Mass18Audit.lean). Run `lake build Mass18` and `lake env lean Mass18Audit.lean`.

## The two mass integrals at the prescribed entropy

[Left and right superlevel lengths](Run18MassCutLength.lean) recover the two Gaussian masses at their entropy, including [the common uniform value](Run18MassCutResult.lean). [The power sum](Run18MassCutPower.lean) is also expanded for order 1+b.

[13 theorems](MassCut18.tsv) · [audit](MassCut18Audit.lean). Run `lake build MassCut18` and `lake env lean MassCut18Audit.lean`.

## The exact positive-part cost integral

[The Gaussian formula](Run18MassCostResult.lean) is absolutely integrable for every finite signed offset. [Contact with a supporting price](Run18MassCostEnvelope.lean) gives the derivative. The positive-part integrand vanishes beyond the absolute offset. Both signs and the uniform point are included.

[9 theorems](MassCost18.tsv) · [audit](MassCost18Audit.lean). Run `lake build MassCost18` and `lake env lean MassCost18Audit.lean`.

## Finitely many levels with inequivalent minimizers

[The statement for distributions](Run18SameTieResult.lean) counts two minimizers only if no permutation relates them. It covers every fixed order above one and all nonempty dimensions. [The proof](Run18SameTieFinite.lean) treats differing support sizes and equal sizes separately.

[5 theorems](SameTie18.tsv) · [audit](SameTie18Audit.lean). Run `lake build SameTie18` and `lake env lean SameTie18Audit.lean`.

## Finitely many ties for the two shapes at one size

For every fixed order above one and every size larger than two, [the two endpoint costs](Run18SameBranchResult.lean) agree at only finitely many levels in their common open cell. Analytic matching excludes accumulation at the uniform limit. At size two the two descriptions are permutations.

[6 theorems](SameBranch18.tsv) · [audit](SameBranch18Audit.lean). Run `lake build SameBranch18` and `lake env lean SameBranch18Audit.lean`.

## Analytic matching at a strict minimum

[The matching map](Run18MergerResult.lean) takes small positive arguments to positive arguments of the same height as their negatives. Factoring the analytic germ and inverting a regular coordinate also covers a vanishing second derivative.

[7 theorems](Merger18.tsv) · [audit](Merger18Audit.lean). Run `lake build Merger18` and `lake env lean Merger18Audit.lean`.

## Theorem 182 · one integral per jump statistic

[The formal statement and direction counts](Run18TwinStatisticResult.lean) apply in every nonempty finite dimension at order 1+b with b positive. [The actual clipped deficits](Run18TwinLagArea.lean) determine the two durations. [Their sum](Run18TwinSpanResult.lean) gives the full interval length outside a finite exceptional set. [The normalized integrand](Run18TwinMeanResult.lean) agrees almost everywhere with a finite sum of interval indicators and is integrable for **any real-valued statistic**. Only its values at the finite event set matter. The first interval contributes zero. Each direct change is counted once, including the last interval ending at log n. An isolated tie with unchanged neighboring sizes contributes nothing.

[34 theorems](Twin18.tsv) · [audit](Twin18Audit.lean). Run `lake build Twin18` and `lake env lean Twin18Audit.lean`.

## The exact clipped support deficit

[Each clipped cost gap](Run18TwinDeficitBasic.lean) belongs to the unit interval and vanishes precisely on the support winners. [It is Borel measurable](Run18TwinDeficitResult.lean), including isolated ties and absent rows.

[4 theorems](TwinDeficit18.tsv) · [audit](TwinDeficit18Audit.lean). Run `lake build TwinDeficit18` and `lake env lean TwinDeficit18Audit.lean`.

## Constancy between consecutive direct changes

[The neighboring indices](Run18TwinPlateauWindow.lean) determine the support away from an isolated tie. [The right index is constant](Run18TwinPlateauResult.lean) on each connected interval free of actual changes.

[4 theorems](TwinPlateau18.tsv) · [audit](TwinPlateau18Audit.lean). Run `lake build TwinPlateau18` and `lake env lean TwinPlateau18Audit.lean`.

## Signed jump and direction at a prescribed entropy

[The set of changes is finite](Run18TwinJumpIndex.lean). [The difference of two weighted integral sums](Run18TwinJumpResult.lean) is exactly the left support size minus the right. Positive means a decrease, negative an increase, and zero includes isolated ties with no change.

[7 theorems](TwinJump18.tsv) · [audit](TwinJump18Audit.lean). Run `lake build TwinJump18` and `lake env lean TwinJump18Audit.lean`.

## Read both adjacent indices by integration

[The side indicator](Run18TwinReadSide.lean) is stable for small positive lags. [The two integrals and a finite weighted sum](Run18TwinReadResult.lean) identify each adjacent support size at every interior entropy.

[5 theorems](TwinRead18.tsv) · [audit](TwinRead18Audit.lean). Run `lake build TwinRead18` and `lake env lean TwinRead18Audit.lean`.

## A measurable one-sided test

[The missing-support set is Borel](Run18TwinMeasureBasic.lean). [Two nested indicator integrals](Run18TwinMeasureResult.lean) recover any one-sided decision that is locally constant for positive lags.

[5 theorems](TwinMeasure18.tsv) · [audit](TwinMeasure18Audit.lean). Run `lake build TwinMeasure18` and `lake env lean TwinMeasure18Audit.lean`.

## Unique one-sided support sizes everywhere inside the range

[A punctured neighborhood](Run18TwinSidesWindow.lean) avoids the finite exceptional set. [The left and right support sets](Run18TwinSidesResult.lean) are singletons even at ties and support thresholds, with no requirement that the two sides agree.

[4 theorems](TwinSides18.tsv) · [audit](TwinSides18Audit.lean). Run `lake build TwinSides18` and `lake env lean TwinSides18Audit.lean`.

## Constant support off a finite set

Removing [ties and logarithmic thresholds](Run18TwinCellsBasic.lean) leaves [a unique constant minimizing support size](Run18TwinCellsResult.lean) on each connected interval in the interior entropy range.

[7 theorems](TwinCells18.tsv) · [audit](TwinCells18Audit.lean). Run `lake build TwinCells18` and `lake env lean TwinCells18Audit.lean`.

## Local persistence of the unique minimizing support

[Feasibility and continuity](Run18TwinOpenSlots.lean) hold locally away from logarithmic thresholds. [A unique support winner persists](Run18TwinOpenResult.lean) through a neighborhood of each such level.

[6 theorems](TwinOpen18.tsv) · [audit](TwinOpen18Audit.lean). Run `lake build TwinOpen18` and `lake env lean TwinOpen18Audit.lean`.

## Finitely many support ties at every fixed order

For every finite nonempty dimension and every real order above one, [only finitely many positive entropy levels admit minimizing laws with different support sizes](Run18TwinTiesResult.lean). [A common initial interval](Run18TwinTiesBasic.lean) removes the entropy floor. This concerns distinct support sizes. Two different sorted laws of the same size require a separate argument.

[5 theorems](TwinTies18.tsv) · [audit](TwinTies18Audit.lean). Run `lake build TwinTies18` and `lake env lean TwinTies18Audit.lean`.

## Pairwise intersections of the original support costs

[The signed line realizes the smaller nonuniform row](Run18TwinSlotsRay.lean). For any two distinct sizes [the exact support costs](Run18TwinSlotsResult.lean) coincide only finitely often over their feasible range above a positive floor. The smaller uniform endpoint is included.

[3 theorems](TwinSlots18.tsv) · [audit](TwinSlots18Audit.lean). Run `lake build TwinSlots18` and `lake env lean TwinSlots18Audit.lean`.

## Unconditional finiteness above any positive entropy floor

[The binary comparison](Run18TwinAnchorBinary.lean) handles the two-label endpoint. [Reflection and separation](Run18TwinAnchorTail.lean) supply the nonidentity witness in every case. [The resulting set of entropy levels](Run18TwinAnchorResult.lean) is finite for every positive floor and every larger right branch.

[7 theorems](TwinAnchor18.tsv) · [audit](TwinAnchor18Audit.lean). Run `lake build TwinAnchor18` and `lake env lean TwinAnchor18Audit.lean`.

## Analytic comparison across the uniform point

[The entire signed profile](Run18TwinCompareRange.lean) stays inside the domain of a larger right branch. [The compact zero-set theorem](Run18TwinCompareResult.lean) requires a nonzero value of the difference, which remains an explicit hypothesis in this step.

[6 theorems](TwinCompare18.tsv) · [audit](TwinCompare18Audit.lean). Run `lake build TwinCompare18` and `lake env lean TwinCompare18Audit.lean`.

## Separation near the lower endpoint

[Secant control](Run18TwinTailSlope.lean) implies [eventual strict decrease of the difference](Run18TwinTailResult.lean) against any comparator analytic at log k. The difference is eventually nonzero. The endpoint itself need not belong to the open binary branch.

[3 theorems](TwinTail18.tsv) · [audit](TwinTail18Audit.lean). Run `lake build TwinTail18` and `lake env lean TwinTail18Audit.lean`.

## Secants of the binary reward

[The supporting price](Run18TwinSecantDual.lean) gives [a multiplicity-independent comparison](Run18TwinSecantResult.lean) for nonnegative offsets x < y. The reward drop times α is at least x times the power-sum increase.

[6 theorems](TwinSecant18.tsv) · [audit](TwinSecant18Audit.lean). Run `lake build TwinSecant18` and `lake env lean TwinSecant18Audit.lean`.

## Regular entropy coordinates on both orientations

[Local analytic inversion](Run18TwinInverseLocal.lean) applies because [the entropy derivative is strictly negative](Run18TwinInverseEntropy.lean) for positive offsets. [The original binary track](Run18TwinInverseResult.lean) is real analytic on its whole open entropy range.

[7 theorems](TwinInverse18.tsv) · [audit](TwinInverse18Audit.lean). Run `lake build TwinInverse18` and `lake env lean TwinInverse18Audit.lean`.

## Entropy on the signed binary profile

[The reflected entropy](Run18TwinLevelBase.lean) has the correct value at zero. On each positive ray [the scale law and endpoint limit](Run18TwinLevelResult.lean) identify the reward with the original cost at the induced entropy.

[10 theorems](TwinLevel18.tsv) · [audit](TwinLevel18Audit.lean). Run `lake build TwinLevel18` and `lake env lean TwinLevel18Audit.lean`.

## Analytic continuation through the uniform law

[Reflection](Run18TwinRaySymmetry.lean) exchanges the two label blocks. [A signed real analytic reward](Run18TwinRayResult.lean) thus describes both orientations on one real line and is regular through the zero offset.

[6 theorems](TwinRay18.tsv) · [audit](TwinRay18Audit.lean). Run `lake build TwinRay18` and `lake env lean TwinRay18Audit.lean`.

## Strict support ordering on a common initial interval

[The threshold](Run18StartSupportMono.lean) works for all dimensions from three up to a fixed cap and all orders above a fixed lower bound greater than one. [Every larger feasible support](Run18StartSupportResult.lean) then costs strictly more than support two.

[5 theorems](StartSupport18.tsv) · [audit](StartSupport18Audit.lean). Run `lake build StartSupport18` and `lake env lean StartSupport18Audit.lean`.

## A guaranteed initial entropy interval

[The threshold](Run18StartBandRate.lean) is positive and below log 2. For every order above one and dimension at least three [the open interval below it](Run18StartBandResult.lean) has binary minima and full-support maxima. Both stopping layers for the maxima are one.

[4 theorems](StartBand18.tsv) · [audit](StartBand18Audit.lean). Run `lake build StartBand18` and `lake env lean StartBand18Audit.lean`.

## Optimal supports from fixed-endpoint integrals

[The pivot counts](Run18AnglePivotCount.lean) use the weighted moments with explicit limits. [Their support set](Run18AnglePivotResult.lean) is exact for either extremum in every nonempty dimension and includes ties.

[6 theorems](AnglePivot18.tsv) · [audit](AnglePivot18Audit.lean). Run `lake build AnglePivot18` and `lake env lean AnglePivot18Audit.lean`.

## Weighted moments with an input-only lower limit

[The row integral](Run18AngleTraceRow.lean) is valid for every continuously differentiable test. [Signed power sums](Run18AngleTraceResult.lean) use only the input data for the interval endpoints, including at the merged-face entropy. This also covers empty stationary rows and ties.

[3 theorems](AngleTrace18.tsv) · [audit](AngleTrace18Audit.lean). Run `lake build AngleTrace18` and `lake env lean AngleTrace18Audit.lean`.

## Complete labelled classification with a single angular count integral

[The new table](Run18AngleTableResult.lean) gives exactly all maximizing and minimizing laws for every `n ≥ 1`, `α > 1` and `0 ≤ h ≤ log n`, including ties. The [angle list](Run18AngleTableAngles.lean) needs one phase integral for the count, then bounded integral tests for the ordered angles. In low entropy all phase evaluations start at or above the explicit positive cutoff. Exact real comparisons and radial integrals remain.

[5 theorems](AngleTable18.tsv) · [audit](AngleTable18Audit.lean). Run `lake build AngleTable18` and `lake env lean AngleTable18Audit.lean`.

## Recover each rank without integrating below the cutoff

[The clipping identity](Run18AngleRankResult.lean) replaces `C(t)` by `C(max(a,t))` for the lower limit `a` fixed by the input. Every integer threshold and hence the ordered angular list remain unchanged.

[3 theorems](AngleRank18.tsv) · [audit](AngleRank18Audit.lean). Run `lake build AngleRank18` and `lake env lean AngleRank18Audit.lean`.

## One phase integral and a ceiling for each stationary count

[The exact count](Run18AngleCountResult.lean) is `⌈∫ₐ¹ R⌉ − 1`, with `a = 0` above `log(k+l)` and `a = δ(α,k+l+m)` otherwise. The integrand is interval integrable on this range. This avoids nested counting and a preliminary root search. It uses the [Hungerbühler–Wasem phase method](https://arxiv.org/abs/1808.09690) with a boundary correction absorbed by the ceiling. The original uncut low-entropy integral is a separate question.

[5 theorems](AngleCount18.tsv) · [audit](AngleCount18Audit.lean). Run `lake build AngleCount18` and `lake env lean AngleCount18Audit.lean`.

## One positive cutoff for every dimension at fixed order

[The uniform bound](Run18AngleCutResult.lean) substitutes the established rank bound for the support size. For fixed `α > 1` it gives one positive left interval free of three-level stationary angles in every dimension at every `h ≤ log(k+l)`. It can be very small.

[4 theorems](AngleCut18.tsv) · [audit](AngleCut18Audit.lean). Run `lake build AngleCut18` and `lake env lean AngleCut18Audit.lean`.

## An explicit interval containing no stationary triple

[The positive lower cutoff](Run18AngleFloorResult.lean) is `δ(α,r) = min(α−1,1) Φ(−2U(α−1))^(r−1)/2` for `r=k+l+m`. Every three-level stationary ratio satisfies `u > m δ(α,r)` at `h ≤ log(k+l)`. The proof applies to all stationary candidates, including those that lose the comparison.

[3 theorems](AngleFloor18.tsv) · [audit](AngleFloor18Audit.lean). Run `lake build AngleFloor18` and `lake env lean AngleFloor18Audit.lean`.

## A mass bound on the stationary angle at low entropy

[The scalar inequality](Run18AngleBoundResult.lean) gives `u > min(α−1,1) M c` for three positive levels `a>b>c` and weights `K,L,M` with the stated normalization, stationarity and `h ≤ log(K+L)`. Here `M c` is the mass of the smallest group. The proof combines the largest atom bound with Bernoulli's inequality.

[6 theorems](AngleBound18.tsv) · [audit](AngleBound18Audit.lean). Run `lake build AngleBound18` and `lake env lean AngleBound18Audit.lean`.

## All labelled optimizers using the signed radius

[The equivalence](Run18ScaleWinsResult.lean) covers every finite `n ≥ 1`, every `α > 1`, the closed entropy interval, both objectives and all ties. Uniform entries are evaluated directly. The signed radius is used both in generating the angles and in recovering the laws and values. This is an exact real integral construction, with the nested phase count in the low-entropy branch.

[4 theorems](ScaleWins18.tsv) · [audit](ScaleWins18Audit.lean). Run `lake build ScaleWins18` and `lake env lean ScaleWins18Audit.lean`.

## The stationary table with the signed radial formula

[The index table](Run18ScaleTableResult.lean) uses the signed radial integral at every angular evaluation, then phase integrals to compute the candidate angles. Both branches of the count are covered. At and below `log(k+l)` the construction uses the bounded nested count.

[7 theorems](ScaleTable18.tsv) · [audit](ScaleTable18Audit.lean). Run `lake build ScaleTable18` and `lake env lean ScaleTable18Audit.lean`.

## Signed scale inversion for the Gaussian entropy problem

[The radial part of item 24](Run18ScaleOrbitResult.lean) now follows for `α > 1`, `log k < h < log(k+l+m)`, positive outer multiplicities and `0 < u < 1`. The signed integral is finite and reconstructs the unique entropy radius. It includes the two-level choice `l = 0`, `u = 1/2`. Convergence of the separate uncut angular integral at low entropy remains open in this formalization.

[6 theorems](ScaleOrbit18.tsv) · [audit](ScaleOrbit18Audit.lean). Run `lake build ScaleOrbit18` and `lake env lean ScaleOrbit18Audit.lean`.

## Exact recovery on the original open chart

[The signed formula](Run18ScaleLocateResult.lean) recovers the radius of a positive simple zero under the stated regularity and growth conditions. The kernel is interval integrable and the corrected map has derivative zero at the crossing. Equality of kernels is only required in the open interval.

[4 theorems](ScaleLocate18.tsv) · [audit](ScaleLocate18Audit.lean). Run `lake build ScaleLocate18` and `lake env lean ScaleLocate18Audit.lean`.

## Twice continuously differentiable extension across infinity

[The compactified profile](Run18ScaleCompactResult.lean) and its derivative are continuously differentiable across `t=1`, with both derivatives zero there. [The slope formulas](Run18ScaleCompactSlope.lean) preserve the slope at zero and give strict monotonicity on the closed interval from positive derivative at every positive radius.

[7 theorems](ScaleCompact18.tsv) · [audit](ScaleCompact18Audit.lean). Run `lake build ScaleCompact18` and `lake env lean ScaleCompact18Audit.lean`.

## Chain rule in the open chart

[The formulas](Run18ScaleChainFirst.lean) give `p′(d)(1+d)²` and `p″(d)(1+d)⁴ + 2p′(d)(1+d)³`. The second expression is [continuous](Run18ScaleChainResult.lean) wherever the chart is regular to the left of the endpoint.

[3 theorems](ScaleChain18.tsv) · [audit](ScaleChain18Audit.lean). Run `lake build ScaleChain18` and `lake env lean ScaleChain18Audit.lean`.

## Constant extension at a flat endpoint

[The extension](Run18ScaleGlueResult.lean) is continuously differentiable when the derivative tends to zero. This is standard analysis. A [more general gluing argument](https://github.com/qinz1yang/differential-geometry/blob/260d78bde1734eea2c25ed8b015c254d680f481f/DifferentialGeometry/Analysis/Calculus/Derivative/Gluing.lean) also uses the one-sided extension lemmas in Mathlib. This file derives the exact derivative function needed for a second application.

[9 theorems](ScaleGlue18.tsv) · [audit](ScaleGlue18Audit.lean). Run `lake build ScaleGlue18` and `lake env lean ScaleGlue18Audit.lean`.

## Derivative limits at the compactification endpoint

[The endpoint estimates](Run18ScaleLimitResult.lean) send both transformed derivative expressions to zero as `t ↑ 1`, for `d = t/(1-t)`. In fact a factor `(1+d)^k` for any natural `k ≤ 5` preserves convergence to zero under the sixth-order decay bound.

[5 theorems](ScaleLimit18.tsv) · [audit](ScaleLimit18Audit.lean). Run `lake build ScaleLimit18` and `lake env lean ScaleLimit18Audit.lean`.

## Strictly positive radial derivative without a middle-block restriction

[The derivative](Run18ScaleStrictResult.lean) is positive for all `d > 0`, orders `α > 1` and directions in `[0,1]`. The dedicated binary proof removes the unused component before differentiating and uses the balance of the remaining probabilities.

[2 theorems](ScaleStrict18.tsv) · [audit](ScaleStrict18Audit.lean). Run `lake build ScaleStrict18` and `lake env lean ScaleStrict18Audit.lean`.

## Vanishing derivative at equal probabilities

[The origin identity](Run18ScaleOriginResult.lean) follows from differentiating conservation of mass at equal probabilities. It includes the two-block case. Related variational arguments appear in [FourQubitEntropy](https://github.com/cmbant/qubit-entropy/blob/e11408895c80843ba5715b80afe0d7e9ebdb82d1/lean/FourQubitEntropy/RenyiSingleCrossing.lean) for a different objective on four-point vectors.

[2 theorems](ScaleOrigin18.tsv) · [audit](ScaleOrigin18Audit.lean). Run `lake build ScaleOrigin18` and `lake env lean ScaleOrigin18Audit.lean`.

## Radial regularity for every block profile

[The full power sum](Run18ScaleSmoothResult.lean) is analytic on the real axis and both derivatives decay at least as `d⁻⁶` as `d → +∞`. This covers all orders above one, arbitrary real directions and positive outer multiplicities. For an empty middle block its entire summand is zero.

[8 theorems](ScaleSmooth18.tsv) · [audit](ScaleSmooth18Audit.lean). Run `lake build ScaleSmooth18` and `lake env lean ScaleSmooth18Audit.lean`.

## Gaussian product probabilities in arbitrary directions

[The power profile](Run18ScaleMixResult.lean) is real analytic with sixth-order decay of its first two derivatives. Directions may be any reals and multiplicities may vanish. The bound follows from a product of CDFs integrated against the standard normal density.

[4 theorems](ScaleMix18.tsv) · [audit](ScaleMix18Audit.lean). Run `lake build ScaleMix18` and `lake env lean ScaleMix18Audit.lean`.

## Powers at orders arbitrarily close to one

[The transfer](Run18ScalePowerResult.lean) preserves sixth-order decay of both derivatives for `p^α` at every real `α > 1` when `0 < p ≤ 1`. The second derivative uses a bound on `(p′)²/p` so no lower cutoff on `p` is required.

[5 theorems](ScalePower18.tsv) · [audit](ScalePower18Audit.lean). Run `lake build ScalePower18` and `lake env lean ScalePower18Audit.lean`.

## A local Glaeser-type bound for small probabilities

[The estimate](Run18ScaleSquareResult.lean) gives `d⁶ (p′)² ≤ D p` for `d ≥ 2` using nonnegativity and local derivative bounds. Glaeser estimates are classical. A different Lean application occurs in [Vlasov](https://github.com/matthewrosenzweigwork-max/Vlasov/blob/7d282e94a3e264c97d28530794416c5dd53e1373/Mean-field%20limit/Kinetic-Riesz/Lean/KineticRiesz/Impl/LaneB/Glaeser.lean).

[5 theorems](ScaleSquare18.tsv) · [audit](ScaleSquare18Audit.lean). Run `lake build ScaleSquare18` and `lake env lean ScaleSquare18Audit.lean`.

## Decay of integrated radial derivatives

[Gaussian product probabilities](Run18ScaleEvalResult.lean) have first and second radial derivatives bounded in absolute value by C/|d|⁶ for nonzero d. The proof passes through the analytic bounded-continuous-function family and its continuous linear Gaussian integral. The constant depends on the direction and multiplicities.

[6 theorems](ScaleEval18.tsv) · [audit](ScaleEval18Audit.lean). Run `lake build ScaleEval18` and `lake env lean ScaleEval18Audit.lean`.

## Shifted Gaussian distribution factors in every direction

[All three factors](Run18ScaleShiftResult.lean) satisfy the product estimates and sixth-order decay bounds for the two radial derivatives as specified in `ScaleJet18`. The direction components may have either sign or vanish. The estimate is uniform in radius for each fixed direction and multiplicity triple.

[7 theorems](ScaleShift18.tsv) · [audit](ScaleShift18Audit.lean). Run `lake build ScaleShift18` and `lake env lean ScaleShift18Audit.lean`.

## Second derivative bounds for products and powers

[Closure under finite powers and products](Run18ScaleJetResult.lean) preserves the sixth-order derivative estimates for any three multiplicities, including zero. [The two-factor bound](Run18ScaleJetMul.lean) uses the explicit constant A+B+2AB.

[9 theorems](ScaleJet18.tsv) · [audit](ScaleJet18Audit.lean). Run `lake build ScaleJet18` and `lake env lean ScaleJet18Audit.lean`.

## A Gaussian majorant for radial derivatives

[Sixth-order bound](Run18ScaleEnvelopeResult.lean). For nonzero shift speed a, the quantity d⁶(1+|t+ad|)φ(t+ad) is bounded by M(a)(1+t⁶), integrable against the standard Gaussian. The elementary estimate uses an eighth-power density bound. No claim of sharp constants is made.

[8 theorems](ScaleEnvelope18.tsv) · [audit](ScaleEnvelope18Audit.lean). Run `lake build ScaleEnvelope18` and `lake env lean ScaleEnvelope18Audit.lean`.

## Corrected signed radial integral under explicit hypotheses

[The signed integral](Run18ScaleSignResult.lean) returns the unique simple zero of a strictly increasing residual on [0,1] when the residual and its derivative are C¹ and the endpoint derivatives vanish. The proof verifies integrability and a zero derivative of the correction at the crossing. Applying these hypotheses to the compactified Gaussian power still requires endpoint estimates.

[7 theorems](ScaleSign18.tsv) · [audit](ScaleSign18Audit.lean). Run `lake build ScaleSign18` and `lake env lean ScaleSign18Audit.lean`.

## Optimal patterns and supports from phase power sums

[Row counts](Run18PhasePivotCount.lean) and [the full set of support sizes](Run18PhasePivotResult.lean) for either extremum follow from the phase moments and finite symmetric elimination. This includes inactive rows, every tie, and the entropy endpoints. The low-entropy trace uses the positive cut.

[6 theorems](PhasePivot18.tsv) · [audit](PhasePivot18Audit.lean). Run `lake build PhasePivot18` and `lake env lean PhasePivot18Audit.lean`.

## Exact weighted phase moments at all entropies

[All signed powers](Run18PhaseTrimResult.lean) agree with the finite stationary table. When h ≤ log(k+l), use [a positive cut](Run18PhaseTrimRow.lean) at half the smallest stationary angle, or 1/2 for an empty row. [The tail integral](Run18PhaseTrimTrace.lean) with its exact boundary correction evaluates every C¹ test. This avoids the singular left endpoint. The original uncut low-entropy formula remains open in this formalization.

[5 theorems](PhaseTrim18.tsv) · [audit](PhaseTrim18Audit.lean). Run `lake build PhaseTrim18` and `lake env lean PhaseTrim18Audit.lean`.

## The weighted integral with both Gaussian vertex corrections

[The original weighted trace](Run18PhaseMomentResult.lean) equals the sum over distinct stationary angles for h > log(k+l), with arbitrary C¹ test functions of the objective. The proof includes absolute integrability, the chain rule, and both merged endpoint values. [The tail version](Run18PhaseMomentRow.lean) also works with a positive cut before all roots.

[4 theorems](PhaseMoment18.tsv) · [audit](PhaseMoment18Audit.lean). Run `lake build PhaseMoment18` and `lake env lean PhaseMoment18Audit.lean`.

## Angular objective and merged vertex values

[The Gaussian width](Run18PhaseWidthResult.lean) extends analytically through 1 with the exact width of the trailing merger. Above log(k+l), it also extends through 0 with the exact width of the leading merger. These identities supply the endpoint values for the weighted integral.

[5 theorems](PhaseWidth18.tsv) · [audit](PhaseWidth18Audit.lean). Run `lake build PhaseWidth18` and `lake env lean PhaseWidth18Audit.lean`.

## Complete finite-dimensional optimizer sets from phase integrals

[All labelled laws](Run18PhaseAllResult.lean) for either extremum, n ≥ 1, α > 1 and 0 ≤ h ≤ log n, with every tie. [The triple count](Run18PhaseAllCount.lean) uses the full integral above log(k+l) and positive-lower-limit tails elsewhere. [The table](Run18PhaseAllIndex.lean) uses exact phase thresholds in decreasing order and the direct radial integral. The original low-entropy endpoint convergence and corrected radial identity are separate questions. The algorithm assumes exact real integrals and comparisons.

[8 theorems](PhaseAll18.tsv) · [audit](PhaseAll18Audit.lean). Run `lake build PhaseAll18` and `lake env lean PhaseAll18Audit.lean`.

## Count using only positive lower integration limits

[The nested formula](Run18PhaseCapResult.lean) needs analyticity on (0,1], F(1)=0 and finitely many interior zeros. The corrected phase tail D(v) counts zeros strictly to the right. For t in (0,1), the set of v with D(v)>t/(1−t) has positive length exactly when t<N/(1+N). Thus its outer test has length N/(1+N), which gives N even when N=0. [The first zero output](Run18PhaseCapStop.lean) is at threshold N+1. No integrability assumption at 0 enters this count.

[8 theorems](PhaseCap18.tsv) · [audit](PhaseCap18Audit.lean). Run `lake build PhaseCap18` and `lake env lean PhaseCap18Audit.lean`.

## Exact phase ranks on Gaussian stationarity arcs

On any admissible triple row [the thresholds](Run18PhaseRowRank.lean) recover the stationary angles in strict decreasing order. [The resulting finite set](Run18PhaseRowResult.lean) equals the independent direct integral construction for every allowed h. For h > log(k+l), [the full integral minus one](Run18PhaseRowCount.lean) counts the angles. At smaller entropies this batch uses the independent count for the loop bound.

[10 theorems](PhaseRow18.tsv) · [audit](PhaseRow18Audit.lean). Run `lake build PhaseRow18` and `lake env lean PhaseRow18Audit.lean`.

## Analytic extensions on Gaussian three-level arcs

[The extension](Run18PhaseChartResult.lean) agrees on (0,1) with u(1−u) times the Gaussian stationarity residual. For positive k,l,m and log k < h < log(k+l+m), it is analytic through 1, and also through 0 if h > log(k+l). [The open zero set](Run18PhaseChartInterior.lean) is exactly the set of stationary angles.

[8 theorems](PhaseChart18.tsv) · [audit](PhaseChart18Audit.lean). Run `lake build PhaseChart18` and `lake env lean PhaseChart18Audit.lean`.

## Ordered extraction by phase thresholds

[Rank formula](Run18PhaseRankResult.lean). Suppose F is analytic on (0,1], F(1)=0 and the open zero set is finite. For j starting at 1, the length of {v ∈ (0,1) | ∫ᵥ¹ R > j} is the unique zero with j−1 larger zeros whenever 1 ≤ j ≤ N. The outputs strictly decrease. This ranking argument needs no regularity at zero.

[9 theorems](PhaseRank18.tsv) · [audit](PhaseRank18Audit.lean). Run `lake build PhaseRank18` and `lake env lean PhaseRank18Audit.lean`.

## Integral count and weighted trace of distinct real zeros

Suppose F is analytic on a neighborhood of [a,b], vanishes at both ends, and is nonzero somewhere on [a,b]. [The integral of R minus one](Run18PhaseSumCount.lean) counts distinct interior zeros. For any C¹ weight g, [the weighted integral](Run18PhaseSumTrace.lean) minus the endpoint average is the sum of g over these zeros. The proof includes finiteness and integrability. The count follows [Hungerbühler and Wasem, Theorem 2.4](https://arxiv.org/abs/1808.09690). A singular left endpoint needs separate analysis.

[7 theorems](PhaseSum18.tsv) · [audit](PhaseSum18Audit.lean). Run `lake build PhaseSum18` and `lake env lean PhaseSum18Audit.lean`.

## Weighted phase integral between consecutive zeros

[Cell identity](Run18PhaseCellResult.lean). On [a,b] assume F is analytic, with no zeros in (a,b), and g is C¹. The integral of gR − g′θ exists and equals g(a)θ(a+) − g(b)θ(b−), even when either endpoint is a multiple zero.

[7 theorems](PhaseCell18.tsv) · [audit](PhaseCell18Audit.lean). Run `lake build PhaseCell18` and `lake env lean PhaseCell18Audit.lean`.

## Phase traces and differentiation

[Two one-sided C¹ extensions](Run18PhaseArcResult.lean) give traces −1/2 and 1/2 at each isolated real analytic zero. [Off the zeros](Run18PhaseArcDiff.lean), the derivative is exactly −R. This formalizes the local phase step of [Hungerbühler and Wasem, Theorem 2.4](https://arxiv.org/abs/1808.09690).

[7 theorems](PhaseArc18.tsv) · [audit](PhaseArc18Audit.lean). Run `lake build PhaseArc18` and `lake env lean PhaseArc18Audit.lean`.

## Analytic normal form at an isolated zero

[Local logarithmic derivative](Run18PhaseLogResult.lean). At a real analytic zero a with nonzero germ, F′/F agrees near a with 1/((x−a)q(x)), where q is analytic and q(a) is the reciprocal multiplicity. The equality at a uses Lean’s total division. This prepares the angle argument in [Hungerbühler and Wasem, Theorem 2.4](https://arxiv.org/abs/1808.09690).

[6 theorems](PhaseLog18.tsv) · [audit](PhaseLog18Audit.lean). Run `lake build PhaseLog18` and `lake env lean PhaseLog18Audit.lean`.

## Exact counts of labelled optimizers

[Total and support-specific counts](Run18LabelTotalResult.lean) agree with the cardinalities of the original sets of maximizers or minimizers in every dimension n ≥ 1, for α > 1 and 0 ≤ h ≤ log n. Sum the counts over disjoint multiplicity classes, retaining every tie. The formulas use exact real integrals and comparisons.

[6 theorems](LabelTotal18.tsv) · [audit](LabelTotal18Audit.lean). Run `lake build LabelTotal18` and `lake env lean LabelTotal18Audit.lean`.

## Labelled optimizer counts in any row

[Each row count](Run18LabelOrbitResult.lean) equals the integral count of winning angles times the product of three binomial coefficients. This includes the flat case with two empty blocks and every inadmissible row. The proof identifies a disjoint union of permutation orbits.

[9 theorems](LabelOrbit18.tsv) · [audit](LabelOrbit18Audit.lean). Run `lake build LabelOrbit18` and `lake env lean LabelOrbit18Audit.lean`.

## Distinct assignments to three ordered blocks

For three strictly ordered positive levels with block sizes $k,l,m$, [the number of distinct permutations](Run18LabelBlockResult.lean) is $\binom nk\binom{n-k}l\binom{n-k-l}m$. Each coordinate outside these blocks is zero. The elementary count allows empty blocks and counts each law once.

[8 theorems](LabelBlock18.tsv) · [audit](LabelBlock18Audit.lean). Run `lake build LabelBlock18` and `lake env lean LabelBlock18Audit.lean`.

## All winning patterns and support sizes by bounded elimination

For any positive dimension, $\alpha>1$ and feasible entropy, [the zero test covers every triple of multiplicities](Run18PivotRowsResult.lean), including inadmissible triples. [A finite integer loop yields precisely the support sizes](Run18PivotRowsSupport.lean) of all maximizers or all minimizers. Inputs are the two counts and finite power sums obtained by integration. This is an exact real formula with finite elimination. No floating-point error guarantee is implied. The phase formula in the manuscript remains a separate proof obligation.

[9 theorems](PivotRows18.tsv) · [audit](PivotRows18Audit.lean). Run `lake build PivotRows18` and `lake env lean PivotRows18Audit.lean`.

## Finite symmetric elimination computes the signature

For a real square matrix of order $n$, [the signature of its quadratic form](Run18PivotSigResult.lean) is computed by two runs of at most $n$ projections each, using the matrix and its negative. Each run counts positive pivots. A positive subspace attains this number and a second linear map bounds all positive subspaces. This uses exact real comparisons. Related inertia results include [NLAlib](https://github.com/NLA-lib/NLAlib/blob/2234552c8804a84e625c10eb3fa7c36151549fd2/NLAlib/Matrix/Spectral/InertiaElimination.lean).

[12 theorems](Pivot18.tsv) · [audit](Pivot18Audit.lean). Run `lake build Pivot18` and `lake env lean Pivot18Audit.lean`.

## A complete bounded pivot search

For a symmetric form in dimension $n$, the [ordered scan of $n^2$ pair sums of coordinate vectors](Run18PivotChoiceResult.lean) returns a nonzero quadratic pivot or proves that the form vanishes. The diagonal may vanish identically.

[8 theorems](PivotChoice18.tsv) · [audit](PivotChoice18Audit.lean). Run `lake build PivotChoice18` and `lake env lean PivotChoice18Audit.lean`.

## A rank bound for symmetric elimination

[One projection at a nonzero pivot](Run18PivotFormResult.lean) splits the quadratic form into a signed square and a symmetric remainder. The kernel grows strictly, so the residual step budget decreases by one. The argument is classical. For related work on inertia in Lean see [NLAlib](https://github.com/NLA-lib/NLAlib/blob/2234552c8804a84e625c10eb3fa7c36151549fd2/NLAlib/Matrix/Spectral/InertiaElimination.lean).

[10 theorems](PivotForm18.tsv) · [audit](PivotForm18Audit.lean). Run `lake build PivotForm18` and `lake env lean PivotForm18Audit.lean`.

## Gaussian pattern counts from integral power sums

For every feasible entropy, order above one, positive dimension and admissible row, [the formula counts all winning angles](Run18NewtonRowsResult.lean) for maxima and minima. It is positive exactly for patterns attained by optimizers. Both the global and the row moments come from the integral traces. No stationary root or optimum value is supplied. This uses exact integrals, comparisons and signatures. It does not certify numerical rounding or the manuscript's separate phase integral.

[10 theorems](NewtonRows18.tsv) · [audit](NewtonRows18Audit.lean). Run `lake build NewtonRows18` and `lake env lean NewtonRows18Audit.lean`.

## Two finite moment vectors suffice for exact counting

For a family of $M$ real scores and a subfamily of size $N$, the [count of globally winning indices in the subfamily](Run18NewtonMomResult.lean) takes just two finite vectors as inputs. Their entries are power sums of orders $1$ through $M$ and $1$ through $N$, respectively. Polynomial remainders reduce all moments of higher order. Empty lists and repeated scores are allowed. The formula uses exact positive indices.

[6 theorems](NewtonMom18.tsv) · [audit](NewtonMom18Audit.lean). Run `lake build NewtonMom18` and `lake env lean NewtonMom18Audit.lean`.

## Newton reconstruction with a bounded input range

For a real family of known size $M$, [the first $M$ positive power sums recover the monic score polynomial](Run18NewtonPolyResult.lean) after $M$ simultaneous substitutions. The proof works also for repeated scores and the empty family. It uses mathlib's Newton identities and Viète formula. Related uses of the classical identities in Lean include [PhaseEncoding](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/lean/OAI/Analysis/PlaneSpectrum/PhaseEncoding.lean), [Powers385](https://github.com/JonahGao786/erdos-385-lean/blob/096050b24c6b0ed50f252cbc0f798e52fc46dd84/work/Atg385/Powers385/Newton.lean), [Rhone](https://github.com/cenozoic-works/rhone-theory/blob/65eb9e0a2c9b56595d583f4b5403e9b354726ebd/Rhone/Statistics/SamplingFormulas/GeneDiversitySpectrum.lean).

[7 theorems](NewtonPoly18.tsv) · [audit](NewtonPoly18Audit.lean). Run `lake build NewtonPoly18` and `lake env lean NewtonPoly18Audit.lean`.

## Finite expansion into signatures

[Count all winners in a subfamily](Run18HermiteAlgResult.lean) by a finite linear combination of moment matrix signatures. A monoid algebra expands products of polynomial signs and combines equal polynomial products. The formula covers empty families, ties and vanishing derivatives. The inputs here still include the two score polynomials.

[9 theorems](HermiteAlg18.tsv) · [audit](HermiteAlg18Audit.lean). Run `lake build HermiteAlg18` and `lake env lean HermiteAlg18Audit.lean`.

## Hermite signatures for real score lists

For any real function on the scores and any matrix order at least the number of distinct scores, [the signature is the sum of the signs over distinct scores](Run18HermiteIdxResult.lean). The positive index is proved to be an attained maximum over positive subspaces. Evaluation gives the upper bound and zero-padded interpolation gives the lower bound. This is an independent specialization of a classical method. See also [CatLib](https://github.com/shencebebetterme/CatLib/blob/6ed4e73d58df27602e4f37461a0773b7691d8584/CatLib/LinearAlgebra/PowerMoments.lean), [MathFinLib](https://github.com/formal-applied-math/mathfinlib/blob/d3e38c603e10d079c1f6f53d51f34116cf25231a/MathFinLib/Probability/Analysis/RealRoots/HermiteIdentity.lean), [Azurite](https://github.com/mhogrefe/azurite/blob/ba53eeef03a7578bf059477320ea4f7ce7e978bb/Azurite/Texts/BasuPollackRoy/Chapter4/Section4_3/Theorem_4_58.lean). No numerical matrix algorithm is asserted here.

[10 theorems](HermiteIdx18.tsv) · [audit](HermiteIdx18Audit.lean). Run `lake build HermiteIdx18` and `lake env lean HermiteIdx18Audit.lean`.

## Moment matrices on distinct values

The [quadratic form of the weighted Hankel matrix](Run18HermiteMomResult.lean) splits into a sum of squares with coefficients given by weight times multiplicity. Interpolation gives a right inverse to evaluation as soon as the matrix order reaches the number of distinct scores. These are classical ingredients. Related Lean work on moment factorization and Hermite signatures includes [CatLib](https://github.com/shencebebetterme/CatLib/blob/6ed4e73d58df27602e4f37461a0773b7691d8584/CatLib/LinearAlgebra/PowerMoments.lean), [MathFinLib](https://github.com/formal-applied-math/mathfinlib/blob/d3e38c603e10d079c1f6f53d51f34116cf25231a/MathFinLib/Probability/Analysis/RealRoots/HermiteIdentity.lean), [Azurite](https://github.com/mhogrefe/azurite/blob/ba53eeef03a7578bf059477320ea4f7ce7e978bb/Azurite/Texts/BasuPollackRoy/Chapter4/Section4_3/Theorem_4_58.lean).

[8 theorems](HermiteMom18.tsv) · [audit](HermiteMom18Audit.lean). Run `lake build HermiteMom18` and `lake env lean HermiteMom18Audit.lean`.

## The two sign expressions count winning Gaussian patterns

For every $n\ge1$, $\alpha>1$, $0\le h\le\log n$ and admissible multiplicity row, [the sum of the two sign expressions multiplied together](Run18SignRowsResult.lean) equals the number of winning angles, for either optimization direction. It is positive exactly when that pattern occurs among the optimizers. The count agrees with the indicator trace. This result still evaluates at the distinct row scores. The reduction to moment matrices is a separate step.

[8 theorems](SignRows18.tsv) · [audit](SignRows18Audit.lean). Run `lake build SignRows18` and `lake env lean SignRows18Audit.lean`.

## Global ties inside a subfamily

For a finite family of scores and any subset of indices, [sum the global sign indicator times the local multiplicity expression](Run18SignTiesResult.lean) over the distinct values of the subset. This gives the number of indices in the subset that attain the global maximum. It also holds for the empty subset.

[2 theorems](SignTies18.tsv) · [audit](SignTies18Audit.lean). Run `lake build SignTies18` and `lake env lean SignTies18Audit.lean`.

## Counting copies with derivative signs

At a listed value, the [sum of prefix products of derivative zero tests](Run18SignMultResult.lean) gives exactly its number of occurrences. The proof includes the case in which every value coincides. The first nonzero derivative has order equal to the size of the fiber.

[6 theorems](SignMult18.tsv) · [audit](SignMult18Audit.lean). Run `lake build SignMult18` and `lake env lean SignMult18Audit.lean`.

## A derivative sign test for greatest scores

At each listed score the [product of the scalar sign factors](Run18SignIndicatorResult.lean) equals one precisely for a greatest score and zero otherwise. All ties survive. The auxiliary factorial relation between ordinary derivatives and Taylor coefficients is standard. Related Lean implementations appear in [LeanCanny](https://github.com/edemaine/lean-canny/blob/970f28a5ecefc1327402ade16c068aa4b1b2c183/LeanCanny/Algebra/PolynomialLocalSign.lean), [Hex](https://github.com/kim-em/hex-dev/blob/692c9889ecc496da52cdeedc5632a2b9b8463e84/HexRealClosureTheory/LocalSigns.lean), [NumericalCertificates](https://github.com/lemma-farm/numerical-certificates/blob/b4c28aa0b3b4db894a941c60f2185e21670f77a1/NumericalCertificates/Auxiliary.lean). We use mathlib directly.

[5 theorems](SignIndicator18.tsv) · [audit](SignIndicator18Audit.lean). Run `lake build SignIndicator18` and `lake env lean SignIndicator18Audit.lean`.

## Greatest candidate from Taylor coefficients

For a finite real family of size $M$, form $P(X)=\prod_i(X-f_i)$ with repetitions. At a listed value $z$, [the coefficients of degrees $1$ through $M$ in $P(X+z)$ are all nonnegative exactly when $z$ is greatest](Run18SignTaylorResult.lean). This is the elementary polynomial step in the sign tests of Theorem 24.

[7 theorems](SignTaylor18.tsv) · [audit](SignTaylor18Audit.lean). Run `lake build SignTaylor18` and `lake env lean SignTaylor18Audit.lean`.

## Exactly one winning angle per permutation class

For a fixed admissible multiplicity row and feasible entropy, [an optimal law of that pattern is represented by a unique winning angle](Run18RootClassResult.lean) up to permutation. Conversely every labelling produced from such an angle is optimal and has that pattern. Thus the integral trace count for the row counts permutation classes.

[5 theorems](RootClass18.tsv) · [audit](RootClass18Audit.lean). Run `lake build RootClass18` and `lake env lean RootClass18Audit.lean`.

## Signed moments and winning angle counts from a single trace

Each admissible row now has an [integral formula for every signed power sum and every indicator count](Run18RootMomentPower.lean). With the optimal value given by `orbit11Answer`, [one indicator trace equals the number of globally winning angles](Run18RootMomentResult.lean). Equal values from distinct angles are counted separately. This formula uses exact tests inside integrals.

[5 theorems](RootMoment18.tsv) · [audit](RootMoment18Audit.lean). Run `lake build RootMoment18` and `lake env lean RootMoment18Audit.lean`.

## A zero trace for arbitrary real weights

For continuous $F$ on $(0,1)$ with finitely many zeros, weight each component by the value of $g$ at its right endpoint. The [integral with its final endpoint term removed](Run18RootTraceResult.lean) is exactly the sum of $g$ over distinct zeros. It is integrable for any real-valued $g$. Taking an indicator counts every zero satisfying the specified predicate.

[3 theorems](RootTrace18.tsv) · [audit](RootTrace18Audit.lean). Run `lake build RootTrace18` and `lake env lean RootTrace18Audit.lean`.

## Weights at successive zeros

A [length test](Run18RootNextHit.lean) recovers the first zero to the right, with $1$ as the terminal value. Weighting the reciprocal interval length by this value passed through any function $g$ [extracts $g(c)$ at the least remaining zero $c$](Run18RootNextResult.lean). The final zero-free component contributes $g(1)$.

[6 theorems](RootNext18.tsv) · [audit](RootNext18Audit.lean). Run `lake build RootNext18` and `lake env lean RootNext18Audit.lean`.

## Direct integral classification in every finite dimension

For $n\ge1$, $\alpha>1$ and $0\le h\le\log n$, the [direct output](Run18RootFullResult.lean) equals the complete labelled set of maximizers or minimizers. The definition uses bounded multiplicity loops, integral counts, ranked angles, an integral radial formula, weak comparisons and permutations. There is no angular root search in this definition. Exact nested integrals and exact comparisons are required. The proof gives an alternative to the logarithmic-derivative construction of Theorem 24. It does not verify that specific formula or the prescribed numerical bound in Theorem 20.

[4 theorems](RootFull18.tsv) · [audit](RootFull18Audit.lean). Run `lake build RootFull18` and `lake env lean RootFull18Audit.lean`.

## Direct integral angles and a sufficient extraction depth

For each admissible three-level row, the integral count [equals the number of stationary roots and bounds the first complete depth](Run18RootDirectCount.lean). With the radial scale also given by an integral, the [finite image of ranked angles equals the earlier recursive output](Run18RootDirectResult.lean). The depth bound depends on the row, order and entropy. It uses exact real comparisons and nested integrals.

[8 theorems](RootDirect18.tsv) · [audit](RootDirect18Audit.lean). Run `lake build RootDirect18` and `lake env lean RootDirect18Audit.lean`.

## Recovering the roots by initial counts

Write $N(t)$ for the integral count on $(0,t)$. For $j=0,\ldots,N(1)-1$, the length of $\{t\in(0,1):N(t)\le j\}$ [recovers the root with exactly $j$ predecessors](Run18RootRankAt.lean). The [finite image](Run18RootRankResult.lean) is the complete zero set. Only continuity on the open interval and finiteness of the zero set are required.

[6 theorems](RootRank18.tsv) · [audit](RootRank18Audit.lean). Run `lake build RootRank18` and `lake env lean RootRank18Audit.lean`.

## Counting distinct interior zeros without derivatives

Let $0\le a<b\le1$. For continuous $F$ on $(0,1)$ with finitely many zeros in $(a,b)$, let $L(x)$ be the length of the zero-free component containing $x$ away from the zeros. Then [the number of distinct interior zeros is](Run18RootIntegralResult.lean) $\int_a^b L(x)^{-1}\,dx-1$. The proof establishes integrability and counts each complementary interval once. The construction of $L$ itself uses nested exact integral tests. Related work on counting zeros by integration includes [Hungerbühler and Wasem](https://arxiv.org/abs/1808.09690), whose formula uses derivatives. No novelty claim is made for counting by integration.

[3 theorems](RootIntegral18.tsv) · [audit](RootIntegral18Audit.lean). Run `lake build RootIntegral18` and `lake env lean RootIntegral18Audit.lean`.

## Integrating the reciprocal of the interval length between zeros

For an interior point where $F$ is nonzero, measure the interval of points joined to it without crossing a zero, using the [exact open-interval test](Run18RootMassCell.lean). The reciprocal length [integrates to one on each interval with no interior zero and is additive across cuts at zeros](Run18RootMassResult.lean). Values at the cuts do not affect these integral identities.

[8 theorems](RootMass18.tsv) · [audit](RootMass18Audit.lean). Run `lake build RootMass18` and `lake env lean RootMass18Audit.lean`.

## Exact finite selection of all labelled extrema

For $n\ge1$, $\alpha>1$ and $0\le h\le\log n$, [the finite output equals the entire optimizing set](Run18RootSelectResult.lean) in either direction. Compare the scalar values over the finite stationary table, retain all ties, then take the union over permutations. The formula uses exact real operations, definite integrals and the first equality of consecutive counts. It gives no elementary closed form or prescribed uniform root bound.

[5 theorems](RootSelect18.tsv) · [audit](RootSelect18Audit.lean). Run `lake build RootSelect18` and `lake env lean RootSelect18Audit.lean`.

## A finite stationary candidate table in every dimension

The [bounded integer loops](Run18RootTableIndex.lean) use the first complete angular list for each admissible triple. The resulting indices are precisely the allowed indices. Their [finite image](Run18RootTableResult.lean) equals the full sorted candidate set in either optimization direction for every $\alpha>1$.

[5 theorems](RootTable18.tsv) · [audit](RootTable18Audit.lean). Run `lake build RootTable18` and `lake env lean RootTable18Audit.lean`.

## First complete depth for every admissible triple

The angular test stops when two successive exact counts agree. [The first such depth is the least complete depth](Run18RootListTriple.lean) and is bounded by the actual number of stationary roots. The resulting [finite row test](Run18RootListResult.lean) is equivalent to the full index conditions. It includes uniform laws, two-level laws and rows with no roots. The tests require exact comparisons and integrals.

[6 theorems](RootList18.tsv) · [audit](RootList18Audit.lean). Run `lake build RootList18` and `lake env lean RootList18Audit.lean`.

## First and permanent stopping depth for a finite zero set

The first equality of successive counts defines a depth $D$. For a finite zero set of size $r$, [depth $j$ is complete precisely for $j\ge D$](Run18RootDepthResult.lean), and $D\le r$. The definition uses exact tests and takes no root count as input.

[4 theorems](RootDepth18.tsv) · [audit](RootDepth18Audit.lean). Run `lake build RootDepth18` and `lake env lean RootDepth18Audit.lean`.

## Exact stopping by comparing two successive counts

For a continuous real function on the open unit interval, [the counts at depths $j$ and $j+1$ agree exactly when depth $j$ has extracted every zero](Run18RootStopResult.lean) in the specified open subinterval. Any missed zero forces a new one at the next depth. This uses the exact integral tests defining `orbit11Hits` and allows zeros without a sign change.

[3 theorems](RootStop18.tsv) · [audit](RootStop18Audit.lean). Run `lake build RootStop18` and `lake env lean RootStop18Audit.lean`.

## Finite stationary root sets for the full candidate list

For every $\alpha>1$ and every entropy, [each admissible row has finitely many stationary roots](Run18RootFinResult.lean), including roots that do not optimize the objective. The [singleton statement](Run18RootFinOne.lean) allows the singleton in any of the three positions. This gives qualitative finiteness in Theorem 20. Its numerical bound and parameter cell decomposition remain open in Lean.

[4 theorems](RootFin18.tsv) · [audit](RootFin18Audit.lean). Run `lake build RootFin18` and `lake env lean RootFin18Audit.lean`.

## Finiteness in the last entropy interval

For $(1,l,m)$ with $l,m>0$, $\alpha>1$ and $h>\log(l+m)$, [all stationary roots form a finite set](Run18RootHighResult.lean). An infinite row would put its midpoint at the common value of the two endpoints. Full support and the two-level minimum theorem make this value the global minimum, strictly below the width of a genuine triple. The argument uses the verified minimum theorem and its numerical dependencies.

[3 theorems](RootHigh18.tsv) · [audit](RootHigh18Audit.lean). Run `lake build RootHigh18` and `lake env lean RootHigh18Audit.lean`.

## Matching the two singleton endpoints

The two merger widths have the two-level multiplicities $(k+l,m)$ and $(k,l+m)$. For an infinite row $(1,l,m)$, moving the singleton through the other groups [equates the one-large law, the one-small law and the three-level midpoint](Run18RootEndsResult.lean).

[5 theorems](RootEnds18.tsv) · [audit](RootEnds18Audit.lean). Run `lake build RootEnds18` and `lake env lean RootEnds18Audit.lean`.

## Constant width under the infinite-root hypothesis

An infinite stationary root set forces every interior angle to be stationary. The [width then equals the midpoint width](Run18RootConstResult.lean) on the entire closed interval, with positive solutions of the entropy equation at both ends. The proof uses the zero derivative on the interior and analytic continuation of the radius at each endpoint.

[4 theorems](RootConst18.tsv) · [audit](RootConst18Audit.lean). Run `lake build RootConst18` and `lake env lean RootConst18Audit.lean`.

## Derivative along a stationary triple

For every stationary root with three nonempty groups, the [normalized width has derivative zero](Run18RootPathResult.lean) at its angle. A positive scale solving the entropy equation extends analytically across either merger, agreeing locally with the normalized radius on the open interval.

[5 theorems](RootPath18.tsv) · [audit](RootPath18Audit.lean). Run `lake build RootPath18` and `lake env lean RootPath18Audit.lean`.

## Finiteness through the largest merger entropy

For $r=k+l+m$, $\alpha>1$ and positive multiplicities, [the full root set is finite](Run18RootRowsResult.lean) whenever $h\le\log(r-\min(k,l,m))$. Infinitude would pass to all six orders. For the listed patterns, which contain a singleton, this leaves only $\log(r-1)<h<\log r$. No numerical root count is asserted.

[6 theorems](RootRows18.tsv) · [audit](RootRows18Audit.lean). Run `lake build RootRows18` and `lake env lean RootRows18Audit.lean`.

## Changing order across the two merged configurations

Solutions just outside the unit interval can be rewritten with positive scales and ordinary angle ratios. The [left transition](Run18RootFlipLeft.lean) sends $u<0$ to $-u/(1-u)$ and exchanges the first two multiplicities. The [right transition](Run18RootFlipRight.lean) sends $u>1$ to $1/u$ and exchanges the last two. Both the entropy and stationary equations are preserved.

[6 theorems](RootFlip18.tsv) · [audit](RootFlip18Audit.lean). Run `lake build RootFlip18` and `lake env lean RootFlip18Audit.lean`.

## Finite stationary root sets up to the first merger entropy

For every $\alpha>1$ and positive multiplicities $(k,l,m)$, if $h\le\log(k+l)$ there are [only finitely many stationary gap ratios](Run18RootLowResult.lean), including those that do not optimize the width. Continuation to zero ratio would merge the first two groups and require strictly larger entropy. This is a finiteness result without a numerical bound on the number of roots.

[3 theorems](RootLow18.tsv) · [audit](RootLow18Audit.lean). Run `lake build RootLow18` and `lake env lean RootLow18Audit.lean`.

## A continuation test for infinite stationary root sets

For positive multiplicities and $\alpha>1$, if the stationary gap ratios form an infinite set then [every point of the closed unit interval](Run18RootArcResult.lean) has an open neighborhood on which each ratio has a positive scale solving both the power and stationary equations. The proof includes the compactness and analytic regularity needed for this conclusion. No optimality premise is used.

[6 theorems](RootArc18.tsv) · [audit](RootArc18Audit.lean). Run `lake build RootArc18` and `lake env lean RootArc18Audit.lean`.

## Scale and cardinality bounds for all three-level stationary roots

For $\alpha>1$ and positive multiplicities $(k,l,m)$, [every root](Run18RootBoxResult.lean) has radius at most $2U_{\alpha-1}$, total support at most $N(U_{\alpha-1})$ and $k+l\le N(R_{\alpha-1})$. Equality of secant slopes gives the estimate before any objective comparison. This bounds the search domain. Counting its roots is a separate question.

[3 theorems](RootBox18.tsv) · [audit](RootBox18Audit.lean). Run `lake build RootBox18` and `lake env lean RootBox18Audit.lean`.

## A growing range with uniform error control

There is a [single integer cutoff](Run18WideRangeResult.lean) $d(u)$ increasing to infinity as $u\downarrow0$. For all sufficiently small $u$, the [table](Run18WideRangeTable.lean) gives the full staircase for $2\le N\le d(u)+4$. In arbitrary larger dimensions it gives the tests for supports through $d(u)+3$ and exact ties through the next size. For each $2\le j\le d(u)+2$ the [row estimates](Run18WideRangeRow.lean) have error below $R/(d(u)+1)$ after the common displacement is subtracted on the log scale. The relative errors of the logarithmic spacings in both normalized mass and entropy have the same bound. Here $R=u\log^2(1/u)$. The construction tests entire intervals of orders. It gives no effective lower bound for $d(u)$ and does not reach the prescribed exponential range of Theorem 40.

[10 theorems](WideRange18.tsv) · [audit](WideRange18Audit.lean). Run `lake build WideRange18` and `lake env lean WideRange18Audit.lean`.

## Cancellation in logarithmic entropy spacings

Set $R=u\log^2(1/u)$ and write $H_j$ for the entropy at the tie of supports $j$ and $j+1$. For fixed $j\ge2$ the [logarithmic spacing](Run18WideSpacingAdjacent.lean) is $\log(H_{j+1}/H_j)=\tfrac12\log((j+1)/(j-1))+o(R)$. For a fixed upper transition $S$ in dimension at least four, [the mixed ratio](Run18WideSpacingMixed.lean) satisfies $\log(S/H_j)=\log(m_S/m_j)+o(R)$, where the two masses are the limiting transition values. The positive first corrections cancel.

[6 theorems](WideSpacing18.tsv) · [audit](WideSpacing18Audit.lean). Run `lake build WideSpacing18` and `lake env lean WideSpacing18Audit.lean`.

## Returning to the original entropy variable

Let $R=u\log^2(1/u)$ and $L=1-\exp(-\zeta)$. If $M\to m>0$ and $(M-m)/(mR)\to a$, [the entropy itself](Run18WideLogResult.lean) satisfies $\log h=\log(mL)-K(u)-\log u+aR+o(R)$. The proof uses the bound $0\le\log x-\log(1-e^{-x})\le x$ for $x>0$.

[6 theorems](WideLog18.tsv) · [audit](WideLog18Audit.lean). Run `lake build WideLog18` and `lake env lean WideLog18Audit.lean`.

## Strict decreases escape every fixed support size and mass interval

As $u\downarrow0$, let the ambient dimension and both positive entropies $x<y$ vary. If any chosen minimizing supports satisfy $j(x)>k(y)$ throughout, then [both $k(y)$ and $M(u,x)$ tend to infinity](Run18WideEscapeResult.lean). This includes arbitrary choices at ties. No effective growth rate is asserted.

[5 theorems](WideEscape18.tsv) · [audit](WideEscape18Audit.lean). Run `lake build WideEscape18` and `lake env lean WideEscape18Audit.lean`.

## All ambient dimensions, including the smallest fitting dimension

For each fixed $k\ge 2$ and every sufficiently small $u>0$, the test for size $k$ applies to all $h>0$ and all dimensions $N$. If $N<k$ it cannot win. Otherwise the left endpoint is the $(k-1,k)$ tie, or zero excluded for [the binary case](Run18WideRankBinary.lean). The [right endpoint](Run18WideRankResult.lean) is the $(k,k+1)$ tie for $N>k$, and $\log k$ for $N=k$. All positive endpoints are included.

[5 theorems](WideRank18.tsv) · [audit](WideRank18Audit.lean). Run `lake build WideRank18` and `lake env lean WideRank18Audit.lean`.

## The closed entropy interval for a fixed support size

Write $H_j$ for the tie between sizes $j$ and $j+1$. Fix $k\ge3$ and take $u>0$ sufficiently small. In every $N\ge k+1$, [size $k$ wins](Run18WideBandResult.lean) exactly on $[H_{k-1},H_k]$. It is the only winning size [in the interior](Run18WideBandInterior.lean). Both ties are retained.

[4 theorems](WideBand18.tsv) · [audit](WideBand18Audit.lean). Run `lake build WideBand18` and `lake env lean WideBand18Audit.lean`.

## All positive entropies through a fixed support rank

Fix $k\ge2$. For all sufficiently small $u>0$ and every $N\ge k+1$, [a minimizer with support at most $k$ exists](Run18WideWindowResult.lean) exactly up to and including the tie of $k$ and $k+1$. The first $k-1$ thresholds give the entire minimizing family up to that tie. For every positive entropy they determine the set of all winning sizes at most $k$, including the empty set beyond the tie.

[4 theorems](WideWindow18.tsv) · [audit](WideWindow18Audit.lean). Run `lake build WideWindow18` and `lake env lean WideWindow18Audit.lean`.

## The same adjacent tie in every dimension that fits it

For each fixed integer $k\ge2$ and all sufficiently small $u>0$, [the tie between supports $k$ and $k+1$](Run18WideEventResult.lean) occurs at exactly one positive entropy, identical for every $N\ge k+1$. Precisely two permutation orbits minimize there, with $N\binom{N}{k}$ labeled laws altogether. The proof gives no common order threshold for all $k$.

[1 theorem](WideEvent18.tsv) · [audit](WideEvent18Audit.lean). Run `lake build WideEvent18` and `lake env lean WideEvent18Audit.lean`.

## An exact initial table for all dimensions at once

Fix any integer $r\ge0$. For all sufficiently small $u=\alpha-1>0$, [one rule](Run18WideAllResult.lean) covers every $N\ge2$ and every $h>0$ with $M(u,h)\le e\sqrt{(r+1)(r+2)}$. Use the first $\min(N-2,r)$ thresholds. Add two to the strict and weak counts below $h$ to get the two possible support sizes, equal away from ties. The [table](Run18TinyTableClass.lean) gives the minimizers and exact labeled counts. The order bound may depend on $r$. It does not depend on $N$ or a positive lower cutoff for $h$.

[5 theorems](WideAll18.tsv) · [audit](WideAll18Audit.lean). Run `lake build WideAll18` and `lake env lean WideAll18Audit.lean`.

## Excluding large positive supports in every dimension

Fix a compact subset of $(0,\infty)$ for $M$. For all sufficiently small $u>0$, [every minimizer](Run18WideExcludeResult.lean) in any finite dimension has strictly fewer than $\exp(0.49 K(u))$ positive coordinates after a largest one is removed. [A common ultrafilter](Run18WideExcludePath.lean) puts the entropy and width bounds on the same path. Zero coordinates are removed before applying the full-support estimate.

[4 theorems](WideExclude18.tsv) · [audit](WideExclude18Audit.lean). Run `lake build WideExclude18` and `lake env lean WideExclude18Audit.lean`.

## Large supports and a necessary width inequality

Along a full-support minimizing path with $M\to m>0$, write $s>0$ for the limiting normalized mass outside a largest coordinate and $w$ for the limiting truncated support scale. [Comparing with a binary law](Run18WideLowerResult.lean) yields $\sqrt{2}\,s(1+w)\le 2m$.

[3 theorems](WideLower18.tsv) · [audit](WideLower18Audit.lean). Run `lake build WideLower18` and `lake env lean WideLower18Audit.lean`.

## Entropy forces a minimum tail mass

Write $s$ for the limiting mass outside a chosen coordinate divided by $\rho$, and $w$ for the limiting truncated support scale. If $M\to m$, [the entropy deficit](Run18WideMassResult.lean) gives $mL\le s A(w)$. At the truncation endpoint this uses only $mL\le s$.

[4 theorems](WideMass18.tsv) · [audit](WideMass18Audit.lean). Run `lake build WideMass18` and `lake env lean WideMass18Audit.lean`.

## Limits of the support scale

For $d$ followers, [truncate](Run18WideIndexBase.lean) $\sqrt{\log d/K}$ at $11/10$. A limit $w<11/10$ [determines](Run18WideIndexLimit.lean) the limit $u\log d\to\zeta w^2$. A [separate limit](Run18WideIndexRare.lean) handles the small tail when its mass divided by $\rho$ tends to a positive constant.

[4 theorems](WideIndex18.tsv) · [audit](WideIndex18Audit.lean). Run `lake build WideIndex18` and `lake env lean WideIndex18Audit.lean`.

## Leading width bound without a dimension constraint

If $M(u,h)\to m>0$ as $u\downarrow0$, [a single upper bound](Run18WideUpperResult.lean) for the minimum width divided by $\rho(u)\sqrt{K(u)}$ tends to $2m$ and works in all finite dimensions. This is a one-sided bound derived from the binary competitor.

[3 theorems](WideUpper18.tsv) · [audit](WideUpper18Audit.lean). Run `lake build WideUpper18` and `lake env lean WideUpper18Audit.lean`.

## Strict scalar separation for large supports

Let $L=1-e^{-\zeta}$ with $\zeta>1$ and $e^\zeta=1+2\zeta$. Put $A(w)=1-e^{-\zeta(1+w^2)}$ for $0.7\le w<1.1$ and $A(1.1)=1$. A [purely analytic inequality](Run18WideScalarResult.lean) gives

$$ 2A(w)<L\sqrt{2}(1+w)\qquad (0.7\le w\le1.1). $$

The proof uses a [tangent bound](Run18WideScalarLine.lean) and rational inequalities. This is the scalar step in comparing large supports with a binary competitor.

[6 theorems](WideScalar18.tsv) · [audit](WideScalar18Audit.lean). Run `lake build WideScalar18` and `lake env lean WideScalar18Audit.lean`.

## Classification on the whole initial interval

Fix $0<T<\zeta$ and any integer $r\ge0$. For all sufficiently small $u>0$, the [finite table theorem](Run18ThinWholeResult.lean) holds simultaneously for

$$ 2\le N\le1+e^{T/(2u)},\qquad h>0,\qquad M(u,h)\le e\sqrt{(r+1)(r+2)}. $$

All minimizing supports have size at most $r+2$. The first $\min(N-2,r)$ universal transitions suffice to classify and count all minimizers. This includes arbitrarily small positive entropies and the upper endpoint. The theorem keeps $r$ fixed, leaving the growing upper mass range of Theorem 40 open.

[2 theorems](ThinWhole18.tsv) · [audit](ThinWhole18Audit.lean). Run `lake build ThinWhole18` and `lake env lean ThinWhole18Audit.lean`.

## The entire interval up to the first limiting transition

Fix $0<T<\zeta$, where $e^\zeta=1+2\zeta$ and $\zeta>1$. For sufficiently small $u>0$, every $2\le N\le 1+\exp(T/(2u))$ and every $h>0$ with $M(u,h)\le e\sqrt2$, [the only minimizing class](Run18ThinBandResult.lean) is binary. No positive lower mass cutoff is needed. The [upper endpoint](Run18ThinBandBase.lean) uses the strict direction of the shift. The proof transports optimality from a smaller order on the same binary law.

[6 theorems](ThinBand18.tsv) · [audit](ThinBand18Audit.lean). Run `lake build ThinBand18` and `lake env lean ThinBand18Audit.lean`.

## Explicit support gap and full classification below exponent one half

Fix $a<1/2$ and an integer $r\ge0$. On any positive compact mass set with $M\le e\sqrt{(r+1)(r+2)}$, for small enough order excess the [support gap theorem](Run18ThinTableGap.lean) applies in every dimension $N\ge2$. Each minimizer has support at most $r+2$ or more than $e^{aK(u)}$ positive followers.

For $N-1\le e^{aK(u)}$ the [finite table](Run18ThinTableResult.lean) gives the exact value reduction, support sizes, all minimizers and their labeled count using at most $\min(N-2,r)$ thresholds. The smallness condition can depend on the compact set, $a$ and $r$.

[4 theorems](ThinTable18.tsv) · [audit](ThinTable18Audit.lean). Run `lake build ThinTable18` and `lake env lean ThinTable18Audit.lean`.

## A support gap in arbitrary ambient dimension

Restrict centered mass to a fixed compact subset of $(0,\infty)$ and fix $a<1/2$. For sufficiently small order excess, [a common integer bound](Run18ThinBoundCompact.lean) applies to every minimizer with at most $\exp(aK(u))$ positive followers, regardless of how many coordinates are available. Hence any larger winning support must already have more than $\exp(aK(u))$ followers. Existence of such large minimizers is not asserted.

[3 theorems](ThinBound18.tsv) · [audit](ThinBound18Audit.lean). Run `lake build ThinBound18` and `lake env lean ThinBound18Audit.lean`.

## A stronger approximation for all minimizing laws

Along any filter with $u\downarrow0$ and $M\to m\in(0,\infty)$, fix $a<1/2$. Whenever the number of positive followers is at most $e^{aK(u)}$, [the normalized minimum width differs from the sum of the single-label costs](Run18ThinTailResult.lean) by $o(K^{-q})$ uniformly for each fixed nonnegative integer $q$. This uses the [exact equal-mass property](Run18ThinTailFlat.lean) and allows arbitrary ambient dimension.

[3 theorems](ThinTail18.tsv) · [audit](ThinTail18Audit.lean). Run `lake build ThinTail18` and `lake env lean ThinTail18Audit.lean`.

## Negligible overlap for dispersed tails

For fixed $a<1/2$ and $s\ge1$, take a positive reference atom with $1\le d\le e^{aK}$ other positive atoms, each of mass at most $s e^{-K}/d$. The [overlap loss](Run18ThinOverlapResult.lean) is $o(e^{-K}K^{-q})$ for every fixed nonnegative integer $q$, uniformly as $K\to\infty$. The ambient dimension is unrestricted. The other positive masses may differ.

[3 theorems](ThinOverlap18.tsv) · [audit](ThinOverlap18Audit.lean). Run `lake build ThinOverlap18` and `lake env lean ThinOverlap18Audit.lean`.

## Uniform Gaussian tail thresholds for all multiplicities below an exponential bound

Fix $a<1/2$, $s\ge1$, a nonnegative integer $q$ and $\varepsilon>0$. For every sufficiently large $K$ and every real $1\le d\le e^{aK}$, [a threshold](Run18ThinScaleResult.lean) $z\ge1$ satisfies

$$ \Phi(-z)=2s e^{-K}/d,\qquad K^q d\,e^{-2z^2/3}<\varepsilon\Phi(-z). $$

The [scalar estimate](Run18ThinScaleScale.lean) uses the factor $K^{3q+2}\exp(-(1-2a)K)$ after cubing.

[6 theorems](ThinScale18.tsv) · [audit](ThinScale18Audit.lean). Run `lake build ThinScale18` and `lake env lean ThinScale18Audit.lean`.

## A price gap test using individual follower probabilities

Take a label $j$ of positive mass. Let $d$ count the other positive labels and bound each of their probabilities by $x$. For $z\ge1$ let $E=\exp(-2z^2/3)$. If $x+dE<\Phi(-z)$, [every active price gap from the reference](Run18ThinPriceGap.lean) is at least $\sqrt2z$. The [sum of binary widths minus the true width](Run18ThinPriceResult.lean) lies in $[0,2d^2E]$. The proof tests the follower with highest price and integrates a simultaneous-exceedance bound.

[10 theorems](ThinPrice18.tsv) · [audit](ThinPrice18Audit.lean). Run `lake build ThinPrice18` and `lake env lean ThinPrice18Audit.lean`.

## Persistence and uniqueness of each fixed transition

Fix $r\ge0$ and $a<1/6$. For sufficiently small order excess depending on these parameters, [the same positive entropy](Run18TinyEventResult.lean) is the unique coexistence point of support sizes $r+2,r+3$ in **every** dimension $r+3\le N\le\exp(aK(u))$. The [two orbits](Run18TinyEventTie.lean) at this entropy give exactly $N\binom N{r+2}$ labeled minimizers. The assertion does not supply a common order bound for growing $r$.

[3 theorems](TinyEvent18.tsv) · [audit](TinyEvent18Audit.lean). Run `lake build TinyEvent18` and `lake env lean TinyEvent18Audit.lean`.

## Explicit support cutoff up to the limiting threshold

Fix $a<1/6$ and an integer $r\ge0$. On any compact set of positive centered masses with

$$ M\le e\sqrt{(r+1)(r+2)}, $$

every minimizing support has at most $r+2$ elements, simultaneously for all sufficiently small order excess and all $2\le N\le\exp(aK(u))$. The [classification and count](Run18TinyCutResult.lean) use at most $\min(N-2,r)$ thresholds. Equality at the limiting mass is included by the [positive displacement](Run18TinyCutRight.lean). The order range remains asymptotic.

[3 theorems](TinyCut18.tsv) · [audit](TinyCut18Audit.lean). Run `lake build TinyCut18` and `lake env lean TinyCut18Audit.lean`.

## One finite table for growing dimensions

Fix $a<1/6$ and a compact subset of $(0,\infty)$ for the centered mass. For sufficiently small $u>0$, [one finite cutoff](Run18TinyTableResult.lean) $d$ suffices for all $2\le N\le\exp(aK(u))$ and every entropy in this mass range. Put $l=\min(N-1,d)$. Use the first $l-1$ universal transition entropies $H_i$. Set

$$ k=1+\#\{i:H_i<h\},\qquad j=1+\#\{i:H_i\le h\}. $$

[All minimizers](Run18TinyTableClass.lean) have a leader and $k$ or $j$ equal positive followers. The minimum equals the one in dimension $l+1$. The labeled count is $N\binom{N-1}{k}$ for $j=k$ and $N\binom N j$ otherwise. The thresholds use exact real comparisons.

[3 theorems](TinyTable18.tsv) · [audit](TinyTable18Audit.lean). Run `lake build TinyTable18` and `lake env lean TinyTable18Audit.lean`.

## Lifting both minimizing orbits

For $u>0$ and $0<h<\log 2$, suppose the smaller dimension has a known optimal class or an adjacent pair of classes. If all minimizers in a larger dimension fit in the smaller one by support size, [both dimensions have equal minimum values and optimal support sets](Run18TinyLiftResult.lean). The same follower multiplicities describe all optimal laws with the new labels, including both sides of a tie.

[4 theorems](TinyLift18.tsv) · [audit](TinyLift18Audit.lean). Run `lake build TinyLift18` and `lake env lean TinyLift18Audit.lean`.

## A common support bound on compact mass sets

Fix any compact subset of $(0,\infty)$ for the centered mass and $a<1/6$. For all sufficiently small $u>0$, a [single support bound](Run18TinyCompactResult.lean) holds simultaneously for all entropies in this range and all dimensions $N\le\exp(aK(u))$. The [compactness step](Run18TinyCompactUniform.lean) uses a product filter on order excess and integers.

[2 theorems](TinyCompact18.tsv) · [audit](TinyCompact18Audit.lean). Run `lake build TinyCompact18` and `lake env lean TinyCompact18Audit.lean`.

## A dimension-independent support bound for minimizing laws

Let $u\downarrow0$ along any filter with centered mass $M\to m\in(0,\infty)$. Fix $a<1/6$. There is an integer $d$ such that eventually [every minimizer](Run18TinyMinResult.lean) in every dimension $2\le N\le\exp(aK(u))$ has support at most $d+1$.

The proof combines a [binary competitor](Run18TinyMinBound.lean) with the [equal positive follower count](Run18TinyMinCount.lean). This gives an existence bound and leaves the full entropy and dimension range of Theorem 40 open.

[3 theorems](TinyMin18.tsv) · [audit](TinyMin18Audit.lean). Run `lake build TinyMin18` and `lake env lean TinyMin18Audit.lean`.

## Detecting a second atom from a bounded normalized width

Suppose the centered mass tends to a finite $m>0$ and $N\le\exp(aK(u))$ for fixed $a<1/6$. For any fixed upper bound on the normalized width, [every feasible law below that bound](Run18TinyWidthResult.lean) has, after removing a largest atom, an atom of mass greater than $\delta\exp(-K(u))$ for a common $\delta>0$, eventually. The [total mass bound](Run18TinyWidthFloor.lean) works for every deleted label in every dimension.

[3 theorems](TinyWidth18.tsv) · [audit](TinyWidth18Audit.lean). Run `lake build TinyWidth18` and `lake env lean TinyWidth18Audit.lean`.

## Uniform lower bounds near a zero mass

For any real $A$ there is a fixed $\delta>0$ such that for all sufficiently small $u>0$ and every $0\le y\le\delta$, the [normalized single-label cost](Run18TinyCostResult.lean) satisfies $U_u(y)\ge Ay$. The [mean value argument](Run18TinyCostMean.lean) includes the zero endpoint.

[3 theorems](TinyCost18.tsv) · [audit](TinyCost18Audit.lean). Run `lake build TinyCost18` and `lake env lean TinyCost18Audit.lean`.

## Strict increase on the full right half-line

For all sufficiently small $u>0$, the [centered quantile gap](Run18TinySlopeResult.lean) has strictly positive derivative everywhere from $K(u)$ to infinity, including the center. The proof uses a [first correction at the center](Run18TinySlopeCenter.lean) and monotonicity of the exponentially weighted quantile derivative.

[6 theorems](TinySlope18.tsv) · [audit](TinySlope18Audit.lean). Run `lake build TinySlope18` and `lake env lean TinySlope18Audit.lean`.

## All bounded winning support sizes in arbitrary dimension

Fix a support cutoff $D\ge2$. For sufficiently small order excess depending on $D$, [one strictly increasing table](Run18RateWindowTable.lean) uses the thresholds from the least dimensions in which each adjacent pair fits.

For every $N\ge D$ and every $h>0$, the [set of minimizing support sizes up to D](Run18RateWindowResult.lean) is empty or is exactly

$$ \{2+\#\{i:H_i<h\},\;2+\#\{i:H_i\le h\}\}. $$

The table has $D-2$ entries. This assertion alone allows larger winning supports and does not guarantee a nonempty truncation.

[5 theorems](RateWindow18.tsv) · [audit](RateWindow18Audit.lean). Run `lake build RateWindow18` and `lake env lean RateWindow18Audit.lean`.

## Dimensions retaining a given tie

Fix two adjacent support sizes $r+1,r+2$, $r\ge1$. For sufficiently small order excess, the [range theorem](Run18RateRangeResult.lean) gives two possibilities. At the common entropy either all dimensions $N\ge r+2$ retain the tie or precisely those with $r+2\le N\le N_*$ retain it.

If there is a last dimension $N_*$, every minimizer in every larger dimension at this entropy has support strictly larger than $N_*$. The theorem does not decide which alternative occurs.

[3 theorems](RateRange18.tsv) · [audit](RateRange18Audit.lean). Run `lake build RateRange18` and `lake env lean RateRange18Audit.lean`.

## A single possible coexistence entropy across arbitrarily large dimensions

Fix $r\ge1$ and take the order excess sufficiently small depending on $r$. For the two support sizes $r+1,r+2$, **every** positive entropy of coexistence in **any** dimension must equal the [one in dimension $r+2$](Run18RateUniversalUnique.lean). Its relative displacement coefficient is $\kappa$.

In any dimension $N\ge r+2$, [coexistence holds exactly](Run18RateUniversalResult.lean) at that entropy if the minimum value there agrees with the minimum in dimension $r+2$. The theorem allows loss of coexistence in large dimension.

[4 theorems](RateUniversal18.tsv) · [audit](RateUniversal18Audit.lean). Run `lake build RateUniversal18` and `lake env lean RateUniversal18Audit.lean`.

## Transfer of all minimizing support sizes between dimensions

For any order $\alpha>1$ and an entropy feasible in both dimensions, increasing the number of labels gives the following [dichotomy](Run18RateTransferResult.lean).

* If the minimum is unchanged, the smaller set of winning support sizes is exactly the intersection of the larger set with the sizes that fit.
* If the minimum decreases strictly, every new optimizer uses more labels than the entire smaller dimension.

The [downward implication](Run18RateTransferDown.lean) also applies without an initial feasibility check in the smaller dimension.

[4 theorems](RateTransfer18.tsv) · [audit](RateTransfer18Audit.lean). Run `lake build RateTransfer18` and `lake env lean RateTransfer18Audit.lean`.

## The same first displacement at the maximizing shape transition

Fix $N=c+2\ge4$. Let $m$ be the limiting upper threshold and $s$ the genuine change of maximizing shape. The [displacement theorem](Run18RatePeakResult.lean) gives

$$ \frac{M(u,s)-m}{m\,u\log^2(1/u)}\longrightarrow \frac{e^\zeta}{2(2\zeta-1)^3}>0. $$

This is the [same coefficient as for every minimizing support transition](Run18RateEventResult.lean). The theorem also identifies $s$ uniquely. For $0<h\le\log 2$, flat optimizers exist exactly when $h\le s$ and split optimizers exactly when $h\ge s$.

The proof [combines both comparisons](Run18RatePeakLog.lean) before undoing the dilation. It does not establish uniqueness within the split family or treat the degenerate $N=3$ transition.

[4 theorems](RatePeak18.tsv) · [audit](RatePeak18Audit.lean). Run `lake build RatePeak18` and `lake env lean RatePeak18Audit.lean`.

## A lower displacement bound without a choice of converging maximizers

Suppose the flat vector maximizes the limiting cost, its entries are below one, and there is a maximizing law with at least two coordinates at least $\rho$ at each sufficiently small parameter. The [lower estimate](Run18RateLargeResult.lean) then holds along every ultrafilter refining the given filter.

[Deleting a largest coordinate](Run18RateLargeTwo.lean) leaves at least one large follower, excluding convergence to the flat vector. The argument allows changes of the maximizing law and of the largest label.

[4 theorems](RateLarge18.tsv) · [audit](RateLarge18Audit.lean). Run `lake build RateLarge18` and `lake env lean RateLarge18Audit.lean`.

## A lower bound from a maximizing path

Let $M\to m>0$. Suppose the constant vector maximizes the limiting cost on the simplex of mass $m$. If the tails of actual maximizers normalized to this mass converge to a nonconstant vector, the [lower bound](Run18RateLowerResult.lean) gives $d_u\le L/R$ eventually for some $d_u\to0$.

The proof compares the width of the chosen maximizers with the feasible equal-follower law and uses the [simplex constraint](Run18RateLowerShape.lean) at each step.

[3 theorems](RateLower18.tsv) · [audit](RateLower18Audit.lean). Run `lake build RateLower18` and `lake env lean RateLower18Audit.lean`.

## One-sided displacement at a flat maximum

In dimension $N=c+2\ge4$, let $m$ be the upper mass threshold of the limiting problem and suppose $M\to m$. Along any path with a flat maximizing law, the [upper bound](Run18RateUpperResult.lean) gives $L/R\le d_u$ eventually for some $d_u\to0$. Here $L=\log(M/D)-\log m$.

The proof uses the [other limiting winner](Run18RateUpperPartner.lean) to construct a feasible competitor at the true entropy. It does not assume a rate at which $M$ converges.

[4 theorems](RateUpper18.tsv) · [audit](RateUpper18Audit.lean). Run `lake build RateUpper18` and `lake env lean RateUpper18Audit.lean`.

## Exact recovery at a prescribed entropy

The [recovery identity](Run18RateBackRecover.lean) realizes every nonnegative vector of a fixed positive mass as the normalized tail of a feasible law at $0<h<\log 2$. The vector is recovered coordinate by coordinate, even on a face of the simplex.

For $M\to m>0$, the [equal-follower law](Run18RateBackResult.lean) realizes the constant vector. If any flat maximizer exists, this particular representative bounds the width of every feasible law from above.

[7 theorems](RateBack18.tsv) · [audit](RateBack18Audit.lean). Run `lake build RateBack18` and `lake env lean RateBack18Audit.lean`.

## Bounds from comparing two normalized tails

Suppose $M\to m>0$ and the two tails rescaled to mass $m$ tend to a nonconstant vector and a constant vector, respectively. The [comparison theorem](Run18RateCompareResult.lean) constructs a common error $d\to0$. Whenever the first law has at least as large a Gaussian width and at most as large a fixed-mass cost as the second, $d\le L/R$. Under the reversed inequalities, $L/R\le d$.

Both implications are pointwise for all sufficiently small orders along the paths. The comparisons use the actual widths and the costs at the current rescaled vectors.

[3 theorems](RateCompare18.tsv) · [audit](RateCompare18Audit.lean). Run `lake build RateCompare18` and `lake env lean RateCompare18Audit.lean`.

## A nonzero coefficient in comparisons with a constant tail

For two paths with limiting tails $v,w$ of the same positive mass, suppose $w$ is constant and $v\ne w$. The [strict entropy inequality](Run18RateSlopeVector.lean) gives

$$ 2\Big(\sum_jP(w_j)-\sum_jP(v_j)\Big)>0. $$

This standard inequality follows from the [strict tangent bound](Run18RateSlopeTangent.lean), including at zero. The [limit theorem](Run18RateSlopeResult.lean) justifies division of a vanishing remainder by the moving coefficient.

[5 theorems](RateSlope18.tsv) · [audit](RateSlope18Audit.lean). Run `lake build RateSlope18` and `lake env lean RateSlope18Audit.lean`.

## Expansion on a simplex of fixed total mass

Let $M\to m>0$, $T=mY/\sum Y$, $L=\log(M/D)-\log m$, and $\widehat Z=mZ/(CM)$. The [fixed-mass expansion](Run18RateConeResult.lean) for any feasible law in fixed dimension is

$$ \widehat Z=\sum_j F(T_j)-2L\sum_j P(T_j)+m L^2+o(R). $$

The [exact algebra](Run18RateConeIdentity.lean) retains the common quadratic term. No estimate on the speed at which $M$ approaches $m$ is required.

[5 theorems](RateCone18.tsv) · [audit](RateCone18Audit.lean). Run `lake build RateCone18` and `lake env lean RateCone18Audit.lean`.

## A common positive relative shift for all minimizing support changes

Fix $N=n+1\ge2$. For each $1\le r<n$, let $h_r$ denote the [unique entropy](Run18RateEventTable.lean) where minimizers of support sizes $r+1$ and $r+2$ coexist. Write $L_r=e\sqrt{r(r+1)}$. The [simultaneous displacement theorem](Run18RateEventResult.lean) strengthens the order estimate for the lower transitions in Theorem 29:

$$ \frac{M(u,h_r)-L_r}{L_r\,u\log^2(1/u)}\longrightarrow \kappa=\frac{e^\zeta}{2(2\zeta-1)^3}>0. $$

For every tolerance one sufficiently small range of $u$ works for **all** the transitions at this fixed dimension. Every one moves to larger $M$. The theorem gives no dimension-independent range.

[5 theorems](RateEvent18.tsv) · [audit](RateEvent18Audit.lean). Run `lake build RateEvent18` and `lake env lean RateEvent18Audit.lean`.

## The first displacement of every pairwise crossing in a positive compact interval

Fix $1\le r<s$ and $L=e\sqrt{rs}$. Along any path of equalities between the actual widths of these branches as $u\downarrow0$, with $M$ in a compact subset of $(0,\infty)$, the [crossing theorem](Run18RateTieResult.lean) gives

$$ \frac{M-L}{u\log^2(1/u)}\longrightarrow\kappa L,\qquad \kappa=\frac{e^\zeta}{2(2\zeta-1)^3}>0. $$

No convergence of $M$ is assumed. The proof controls the [logarithmic error](Run18RateTieLog.lean) and [undoes the change of scale](Run18RateTieTransfer.lean). Pairwise equality alone need not give global optimality.

[6 theorems](RateTie18.tsv) · [audit](RateTie18Audit.lean). Run `lake build RateTie18` and `lake env lean RateTie18Audit.lean`.

## A gap formula for arbitrary follower counts

Let $Z_r$ be the actual centered width on the branch with one largest atom and $r$ equal followers. For any fixed positive integers $r,s$, put $L_{rs}=e\sqrt{rs}$ and $A_{rs}=2C\log(s/r)$. If $M\to m>0$, the [gap formula](Run18RateCrossResult.lean) is

$$ Z_r-Z_s=A_{rs}M\big(\log(M/D)-\log L_{rs}\big)+o(R). $$

The [one-branch expansion](Run18RateCrossValue.lean) uses the true entropy constraint. The formula includes nonadjacent pairs.

[4 theorems](RateCross18.tsv) · [audit](RateCross18Audit.lean). Run `lake build RateCross18` and `lake env lean RateCross18Audit.lean`.

## An exact mass constraint after rescaling

In fixed dimension suppose $M\to m>0$. For any feasible law delete any largest probability, divide the remaining coordinates by $\rho$ to get $Y$, and put $S=\sum_jY_j$. Write $V=Y/(SD/M)$. Then [the mass of V](Run18RateShapeMass.lean) is exactly $M/D$ for all sufficiently small $u$, and the [centered Gaussian width](Run18RateShapeResult.lean) satisfies

$$ Z=CD\sum_j F(V_j)+o(R),\qquad R=u\log^2(1/u),\quad D=1+\kappa R. $$

Neither the ordering nor convergence of the tail is assumed. [Compactness](Run18RateShapeCompact.lean) and [cancellation on convergent paths](Run18RateShapePath.lean) give the result across changes of support.

[8 theorems](RateShape18.tsv) · [audit](RateShape18Audit.lean). Run `lake build RateShape18` and `lake env lean RateShape18Audit.lean`.

## A common change of scale for all followers

Put $R=u\log^2(1/u)$, $D=1+\kappa R$. The [coefficient](Run18RateDilBase.lean) is strictly positive and equals

$$\kappa=\frac{a_*}{2C}=\frac{e^\zeta}{2(2\zeta-1)^3}.$$

If $Y_u\to v$ in fixed finite dimension and $g_u=1+\kappa R+o(R)$, the [dilation formula](Run18RateDilResult.lean) gives

$$\frac{CD\sum_j F(Y_{u,j}/g_u)-C\sum_j F(Y_{u,j})}{R}\longrightarrow a_*\sum_j P(v_j).$$

The [scalar proof](Run18RateDilScalar.lean) works even at a zero limiting coordinate.

[9 theorems](RateDil18.tsv) · [audit](RateDil18Audit.lean). Run `lake build RateDil18` and `lake env lean RateDil18Audit.lean`.

## Accuracy of the entropy coordinate

Let $S=(1-p_j)/\rho(u)$ be the actual scaled tail mass after deleting a largest coordinate. At fixed finite dimension with $M(u,h)\to m>0$ the [mass theorem](Run18RateMassResult.lean) proves

$$S-M(u,h)=o\big(u\log^2(1/u)\big).$$

The [two finite bounds](Run18RateMassBounds.lean) use the whole tail as an upper bound for each follower and allow zero coordinates. The estimate is independent of which feasible law or largest label is chosen.

[5 theorems](RateMass18.tsv) · [audit](RateMass18Audit.lean). Run `lake build RateMass18` and `lake env lean RateMass18Audit.lean`.

## A first correction for the true Gaussian width

Fix the finite dimension and take $u\downarrow0$ with $M(u,h)\to m>0$. Delete a largest coordinate and divide the others by $\rho(u)$. If these vectors $Y_u$ converge to $v$, the [centered width expansion](Run18RateWidthResult.lean) is

$$\frac{Z_u-C\sum_j F(Y_{u,j})}{u\log^2(1/u)}\longrightarrow a_*\sum_j P(v_j).$$

It applies to any such path of feasible laws. In particular, zeros are permitted and the labels need not have a fixed ranking. The [comparison with scalar costs](Run18RateWidthDeviation.lean) controls the remaining error in the actual Gaussian width.

[4 theorems](RateWidth18.tsv) · [audit](RateWidth18Audit.lean). Run `lake build RateWidth18` and `lake env lean RateWidth18Audit.lean`.

## The scalar correction extends to zero

Let $U_u$ be the centered one-coordinate cost, $F(y)=y((\log y-1)^2+1)$ and $P(y)=y-y\log y$ with both profiles zero at zero. For any nonnegative path $y_u\to y$ the [first correction](Run18RateEndResult.lean) satisfies

$$\frac{U_u(y_u)-C F(y_u)}{u\log^2(1/u)}\longrightarrow a_* P(y).$$

The [endpoint bound](Run18RateEndSmall.lean) controls the whole closed interval $[0,u^2]$. The [joining argument](Run18RateEndPass.lean) allows paths crossing the cutoff arbitrarily often. The leading profile is evaluated at the moving point $y_u$.

[8 theorems](RateEnd18.tsv) · [audit](RateEnd18Audit.lean). Run `lake build RateEnd18` and `lake env lean RateEnd18Audit.lean`.

## Weighted comparison above the shrinking cutoff

For positive scaled probability $y$ set $P(y)=y-y\log y$. Subtract the limiting scalar objective from the centered cost, divide by $R=u\log^2(1/u)$, and subtract $a_*P(y)$. Call the resulting error $E(u,y)$.

For any two moving endpoints $u^2\le x<y$ with finite limits, the [difference theorem](Run18RateCostResult.lean) proves $E(u,y)-E(u,x)\to0$. The [weighted derivative estimate](Run18RateCostWeighted.lean) is combined with an [exact mean-value comparison](Run18RateCostCompare.lean) whose denominator $1+\log^2 t$ stays positive at $t=1$. A separate estimate is needed at the cutoff.

[12 theorems](RateCost18.tsv) · [audit](RateCost18Audit.lean). Run `lake build RateCost18` and `lake env lean RateCost18Audit.lean`.

## Curvature across the logarithmic window

Put $R=u\log^2(1/u)$ and $C=(\zeta-1/2)/2$. The [quadratic coefficient estimate](Run18RateFixResult.lean) gives

$$B(u,K+x)=C+o(R),\qquad |x|\le2\log(1/u),$$

along arbitrary moving arguments in this window. The proof controls the [Gaussian term](Run18RateFixCurve.lean) by its own argument before changing the normalization to the common center $K$. The [entropy term](Run18RateFixTilt.lean) is recovered from the centered slope and an exponential factor. Together these estimates identify the accuracy required to integrate the linear correction down to scaled probabilities $u^2$.

[24 theorems](RateFix18.tsv) · [audit](RateFix18Audit.lean). Run `lake build RateFix18` and `lake env lean RateFix18Audit.lean`.

## First correction to the Taylor slope

Let $R=u\log^2(1/u)$ with $u\downarrow0$. The [linear coefficient](Run18RateQuantResult.lean) in the centered tail expansion satisfies

$$\frac{A(u)}{R}\longrightarrow a_*=\frac{e^\zeta}{4(2\zeta-1)^2}>0,$$

where $A$ is `tailtay18A` and $\zeta>1$ solves $e^\zeta=1+2\zeta$. The [quantile product remainder](Run18RateQuantProduct.lean) is $o(R)$ along every path with $uk$ tending to a positive constant. This identifies the coefficient of the linear term in the log coordinate. A bound on the quadratic coefficient is still needed to control width values.

[9 theorems](RateQuant18.tsv) · [audit](RateQuant18Audit.lean). Run `lake build RateQuant18` and `lake env lean RateQuant18Audit.lean`.

## Leading centering residual on the logarithmic scale

Write $u=\alpha-1$, $L=\log(1/u)$, $R=uL^2$, and let $\zeta>1$ solve $e^\zeta=1+2\zeta$. For the moving center $K$ used in Theorem 29, the [residual limit](Run18RateScaleResidual.lean) is

$$\frac{e^{uK}-1-u(2K-\log(4\pi K)+1)}{uR}\longrightarrow\frac{e^\zeta}{2(2\zeta-1)^2}.$$

The proof retains the quadratic exponential remainder. The linear shift $Q=\zeta-uK$ is $o(R)$ but $Q^2/(uR)$ has a [positive limit](Run18RateScaleResult.lean). The scale $R$ here differs from the probability radius $\rho$. The location of the actual transition still requires a width comparison.

[16 theorems](RateScale18.tsv) · [audit](RateScale18Audit.lean). Run `lake build RateScale18` and `lake env lean RateScale18Audit.lean`.

## Counting all winners at coexistence

Fix $N=c+2\ge4$ with order sufficiently close to one from above. At $h=S$, the [exact number of labeled maximizers](Run18PeakTieResult.lean) is

$$N+N(N-1)k,$$

where $k>0$ counts winning split parameters. It is the weight of row $(1,1)$ at the first complete layer. The [split count](Run18PeakTieSplit.lean) holds at any complete layer even if the equal-tail family also wins. The two sets are [disjoint and finite](Run18PeakTieUnion.lean). The theorem does not assume $k=1$.

[5 theorems](PeakTie18.tsv) · [audit](PeakTie18Audit.lean). Run `lake build PeakTie18` and `lake env lean PeakTie18Audit.lean`.

## Coexistence at the unique maximizing transition

Fix $N=c+2\ge4$. For every sufficiently small $u=\alpha-1>0$ and every $0<h\le\log 2$, the [two equivalences](Run18PeakRightResult.lean) are exact.

* An equal-tail maximizer exists if and only if $h\le S$.
* A three-level maximizer of multiplicities $(1,1,c)$ exists if and only if $h\ge S$.

Thus both shapes win at $S$. A [closed constraint on two labels](Run18PeakRightWinner.lean) persists there by [compactness and strict increase of the maximum](Run18PeakRightClosed.lean). This prevents the right-hand family from collapsing into the equal-tail orbit. The proof leaves open uniqueness within the split family, the rate of convergence of the threshold and the case $N=3$.

[5 theorems](PeakRight18.tsv) · [audit](PeakRight18Audit.lean). Run `lake build PeakRight18` and `lake env lean PeakRight18Audit.lean`.

## Separating the two shapes at a fixed probability scale

Fix $N=c+2\ge4$ and take $u>0$ sufficiently small. At the threshold $S$, [no equal-tail law](Run18PeakPairResult.lean) has two distinct coordinates at least $\rho(u)$, since its normalized follower mass tends to $M_*/(c+1)<1$.

Whenever $|M(u,h)-M(u,S)|<u$ and a split winner exists, [some maximizing law](Run18PeakPairLarge.lean) has two such coordinates. The normalized runner-up on the selected split branch tends to a number strictly above one. The [two-coordinate condition](Run18PeakPairBase.lean) is closed for fixed $u$.

[4 theorems](PeakPair18.tsv) · [audit](PeakPair18Audit.lean). Run `lake build PeakPair18` and `lake env lean PeakPair18Audit.lean`.

## Equal-tail winners at the threshold

For any $S$ satisfying `PeakCut18Shape` and $c\ge1$, [every equal-tail law on this fiber wins](Run18PeakBoundaryResult.lean). The [left limit](Run18PeakBoundaryLeft.lean) uses an actual feasible split competitor at each lower entropy, continuing any specified split shape with its shape parameter fixed. Its width cannot exceed that of the equal-tail law in the limit.

The threshold theorem supplies the required $S$ for $N=c+2\ge4$ and orders sufficiently close to one.

[6 theorems](PeakBoundary18.tsv) · [audit](PeakBoundary18Audit.lean). Run `lake build PeakBoundary18` and `lake env lean PeakBoundary18Audit.lean`.

## A unique threshold for the maximizing shape

Fix $N=c+2\ge4$ and let $u=\alpha-1$ tend to zero from above. Define $S$ as the [supremum](Run18PeakCutEnds.lean) of entropies in $(0,\log 2]$ admitting an equal-tail winner. The [threshold theorem](Run18PeakCutResult.lean) proves that for all sufficiently small $u>0$, $S$ is the unique interior point with the following properties.

* For $0<h<S$, the winners are exactly the $N$ labeled equal-tail laws. Both stopping layers equal one.
* For $S<h\le\log 2$, every winner has three distinct positive values with multiplicities $(1,1,c)$.

The normalized position $M(u,S)$ converges to `splitgain18Threshold c`. This result leaves the fiber at $S$ open.

[5 theorems](PeakCut18.tsv) · [audit](PeakCut18Audit.lean). Run `lake build PeakCut18` and `lake env lean PeakCut18Audit.lean`.

## Order of maximizing shapes near the Shannon limit

Fix $N=c+2\ge4$. For every sufficiently small $u=\alpha-1>0$, the [ordering theorem](Run18PeakSingleResult.lean) applies simultaneously to all $0<h_1<h_2\le\log 2$. A split winner at $h_1$ forces all winners at $h_2$ to be split. An equal-tail winner at $h_2$ forces exactly one winner per leading label at $h_1$. In particular, at most one entropy can admit both shapes.

The [exclusion proof](Run18PeakSingleExclude.lean) compares limiting slopes even for arbitrarily close entropy levels. It gives no uniqueness assertion for the parameter within the split family.

[5 theorems](PeakSingle18.tsv) · [audit](PeakSingle18Audit.lean). Run `lake build PeakSingle18` and `lake env lean PeakSingle18Audit.lean`.

## Realizing the exact normalized slope

Let the two prescribed entropy levels $h_1<h_2$ have the same positive normalized mass limit. Start from a law at $h_1$ with a designated nonleading mass asymptotic to $t\rho$, $t>0$. The [existence theorem](Run18PeakFitResult.lean) gives feasible comparison laws at $h_2$ for which the exact secant in normalized mass converges to $\lambda(\log t)^2$.

The [ratio identity](Run18PeakFitRatio.lean) combines the one-follower comparison with the true entropy correction before passing to the limit. No lower bound on $h_2-h_1$ and no differentiability hypothesis on optimal prices is needed.

[3 theorems](PeakFit18.tsv) · [audit](PeakFit18Audit.lean). Run `lake build PeakFit18` and `lake env lean PeakFit18Audit.lean`.

## Arbitrarily short secants of the true width

On a moving entropy fiber, fix a leader and a follower whose mass divided by $\rho$ tends to $t>0$. If the normalized mass tends to a finite positive limit, the [one-follower comparison](Run18PeakTransferResult.lean) holds on every pair of strictly ordered scaled inputs tending to $t$. The secant of the true width after normalization and binary correction tends to $\lambda(\log t)^2$, with $\lambda=(\zeta-1/2)/2$.

The [discrepancy estimate](Run18PeakTransferGap.lean) is taken on a larger auxiliary interval. Concavity and the two one-sided bounds remove the need to divide approximation errors by the actual spacing. The exact entropy correction is handled separately.

[6 theorems](PeakTransfer18.tsv) · [audit](PeakTransfer18Audit.lean). Run `lake build PeakTransfer18` and `lake env lean PeakTransfer18Audit.lean`.

## Reach a nearby entropy by changing two probabilities

Suppose $u\downarrow0$, the normalized masses of $h_1<h_2$ both tend to $m>0$, and at $h_1$ a chosen nonleading probability divided by $\rho$ tends to $t>0$. The [lift](Run18PeakReachResult.lean) increases this probability, compensates at the leading label, and attains $h_2$ **exactly**. Its new scaled value still tends to $t$. Optimality of the input law is unnecessary.

The [trial increment](Run18PeakReachStep.lean) is the square root of the required positive charge change. Convergence of secant slopes to a positive number ensures an overshoot, so the intermediate value theorem applies.

[10 theorems](PeakReach18.tsv) · [audit](PeakReach18Audit.lean). Run `lake build PeakReach18` and `lake env lean PeakReach18Audit.lean`.

## True change in normalized mass under the two-label transfer

Let $w$ be the combined probability of the two moving labels. Their [charge](Run18PeakChargeBase.lean) is

$$C(u,w,y)=\frac{1-(w-\rho y)^{1+u}-(\rho y)^{1+u}}{(1+u)\rho}.$$

Its [increments](Run18PeakChargeIdentity.lean) give the exact change in normalized mass after multiplication by $(1+u)/D(u)$. Suppose the frozen mass divided by $\rho$ converges to a finite limit and the two scaled endpoints converge to the same positive number. The [secant error](Run18PeakChargeResult.lean) from substituting the binary charge $C(u,1,y)$ tends to zero even after multiplication by the diverging width centering factor. The only spacing requirement is strict order.

[11 theorems](PeakCharge18.tsv) · [audit](PeakCharge18Audit.lean). Run `lake build PeakCharge18` and `lake env lean PeakCharge18Audit.lean`.

## Moving one follower against the leader

For a probability vector choose two distinct labels. Set the follower mass to $\rho y$ and compensate at the leader, freezing every other coordinate. The [affine variation](Run18PeakMoveLaw.lean) is feasible as long as both changed entries are nonnegative. Subtracting the frozen binary costs leaves a [concave normalized width](Run18PeakMoveConcave.lean).

The [comparison error](Run18PeakMoveGap.lean) is exactly the normalized difference between the sum of binary costs and true width. When the leading mass stays at least one half on the enlarged interval, the [secant comparison](Run18PeakMoveWindow.lean) uses the smooth one-follower profile, allowing arbitrarily short inner intervals.

[10 theorems](PeakMove18.tsv) · [audit](PeakMove18Audit.lean). Run `lake build PeakMove18` and `lake env lean PeakMove18Audit.lean`.

## Secants in a hypothetical reversal

In fixed dimension $N=c+2\ge4$, suppose along $u\downarrow0$ a split maximizer occurs at $h_1$ and an equal-tail maximizer at $h_2$, with $0<h_1<h_2\le\log 2$. Start with **any** maximizing law at the lower entropy and take **any** feasible law at the higher one. The [secant](Run18PeakSlopeBound.lean) of centered width per unit change in normalized mass is bounded above by that of the equal-tail branch.

The [asymptotic bound](Run18PeakSlopeResult.lean) stays strictly below $\lambda(\log t)^2$ by a positive constant, where $\lambda=(\zeta-1/2)/2$ and $t$ is the larger quadratic root at the limiting threshold. There is no lower bound on the entropy spacing. This is a necessary condition for a reversal. Excluding it still requires a matching feasible variation.

[5 theorems](PeakSlope18.tsv) · [audit](PeakSlope18Audit.lean). Run `lake build PeakSlope18` and `lake env lean PeakSlope18Audit.lean`.

## The split branch at a limiting tie

Let $N=c+2\ge3$ be fixed. Take any sequence of split maximizing laws with $u\downarrow0$ and normalized mass tending to $m>0$. Under the [leader and runner-up conditions](Run18BandTestChoose.lean), the [rescaled runner-up probability converges](Run18PeakSeparateResult.lean) to

$$t=\frac{m+\sqrt{m^2-4c}}{2}.$$

The result includes the limiting transition. For $c>1$ the [score exclusion](Run18PeakSeparateExclude.lean) rules out a split sequence tending to the constant limiting maximizer there. For $c=1,m=2$ the two limiting profiles agree. The conclusion concerns convergence, with no claim of uniqueness of the finite-order split parameter.

[4 theorems](PeakSeparate18.tsv) · [audit](PeakSeparate18Audit.lean). Run `lake build PeakSeparate18` and `lake env lean PeakSeparate18Audit.lean`.

## Where a reversal of maximizing shapes could occur

Fix $N=c+2\ge3$. On $0<h\le\log 2$ at least one of the [two shapes](Run18PeakPinBase.lean) is maximizing for each order above one. Suppose that along $u\downarrow0$, a split law wins at $h_1$ and an equal-tail law wins at $h_2$ with $0<h_1\le h_2\le\log 2$. Both [normalized masses converge](Run18PeakPinResult.lean) to the same limiting threshold. This includes a possible tie at $h_1=h_2$. No convergence or boundedness of the normalized masses is assumed.

This localizes any possible reversal. The argument alone does not prove a single transition.

[5 theorems](PeakPin18.tsv) · [audit](PeakPin18Audit.lean). Run `lake build PeakPin18` and `lake env lean PeakPin18Audit.lean`.

## Whole subcritical range and stopping at the first layer

Fix $N=c+2\ge3$ and $0<m$ strictly below the limiting split threshold for $c$. There is $\delta>0$ such that whenever $0<u\le\delta$, the [classification](Run18OrderFlatResult.lean) holds for **every** $h>0$ with $M(u,h)\le m$. No positive lower bound on $M$ is needed. The entropy is below $\log 2$. There are exactly $N$ maximizing laws, one per leading label, with [explicit head and equal positive followers](Run18PeakLaw.lean). The first complete layer and the first permanently complete layer both equal one.

The [argument](Run18OrderFlatMove.lean) keeps the proposed maximizing law fixed, moves to a lower order with prescribed normalized mass, then uses strict order comparison. The order bound is existential and depends on $c,m$.

[5 theorems](OrderFlat18.tsv) · [audit](OrderFlat18Audit.lean). Run `lake build OrderFlat18` and `lake env lean OrderFlat18Audit.lean`.

## Exact equal tails below the limiting split

Fix $N=c+2\ge3$. For $u\downarrow0$ suppose the normalized mass $M$ tends to $m$ strictly between zero and the [limiting threshold](Run18SplitGainResult.lean). Among maximizers every follower probability divided by the centering scale converges to $m/(c+1)<1$, even with [varying labels](Run18ScoreFlatScale.lean). The stationary score comparison then forces [exact equality](Run18ScoreFlatEqual.lean) at finite order.

[Uniformly on compact subsets](Run18ScoreFlatUniform.lean) of this range, for all sufficiently small $u>0$ every maximizer has one leader and $c+1$ equal positive followers. This step gives no effective bound on $u$ and excludes the transition itself.

[5 theorems](ScoreFlat18.tsv) · [audit](ScoreFlat18Audit.lean). Run `lake build ScoreFlat18` and `lake env lean ScoreFlat18Audit.lean`.

## Positive score margin below unit scaled mass

At order $1+u$ let $\rho(u)$ be the [centering scale](Run18CenterLawBase.lean). Suppose the largest mass tends to one and the second divided by $\rho(u)$ tends to $d\in(0,1)$. Writing $\zeta$ for the positive solution of $e^\zeta=1+2\zeta$, the [limiting difference](Run18ScoreCenterMargin.lean) in the score test is

$$(e^\zeta-2)(-\log d)>0.$$

The [stationary conclusion](Run18ScoreCenterResult.lean) is eventual exact equality among the positive followers in fixed dimension at least three. The result allows varying leading labels and prices and leaves the boundary $d=1$ open.

[7 theorems](ScoreCenter18.tsv) · [audit](ScoreCenter18Audit.lean). Run `lake build ScoreCenter18` and `lake env lean ScoreCenter18Audit.lean`.

## Excluding a third positive mass from a score inequality

Write $x=v_i-v_j$ for the leader to runner-up gap and $z=-\log p_j$. At order $1+u$ a third, smaller positive probability [forces](Run18ScoreLimitForce.lean) the price gap times the score above $T=(\exp(u\log(p_i/p_j))-1)/u$. The [upper bound](Run18ScoreLimitBound.lean) for that product is the binary quantile times its hazard at $z$, plus an explicit error tending to zero as $x\to\infty$.

The [finite test](Run18ScoreLimitTest.lean) compares these bounds directly. In fixed dimension at least three, along stationary solutions with $u\downarrow0$ and leading mass tending to one, a strictly positive limiting difference between $T$ and the binary product [forces exact equality](Run18ScoreLimitResult.lean) of all positive followers eventually. The limiting sign is a hypothesis of this step.

[7 theorems](ScoreLimit18.tsv) · [audit](ScoreLimit18Audit.lean). Run `lake build ScoreLimit18` and `lake env lean ScoreLimit18Audit.lean`.

## Sharp leading term for the runner-up score

With a stationary pricing solution, write $x=v_i-v_j$ and $s(x)=\varphi(-x/\sqrt2)/(\sqrt2\,\Phi(-x/\sqrt2))$. If the two labels have positive mass and every label other than $i$ has mass at most $p_j$, the [score estimate](Run18ScoreMeanResult.lean) gives

$$\operatorname{gaussianM}(p,v,-v_j)(1-Ne^{4-x})\le s(x)+e^{4-x}.$$

The proof integrates a [one-sided estimate](Run18ScoreMeanPoint.lean) with positive and negative Gaussian tilts, then takes a right derivative at zero. No separation between two distinct follower values is assumed.

[6 theorems](ScoreMean18.tsv) · [audit](ScoreMean18Audit.lean). Run `lake build ScoreMean18` and `lake env lean ScoreMean18Audit.lean`.

## Relative error in a runner-up winning probability

Take a stationary finite law on $N$ labels at order $a>1$ with a pricing solution. Let $i,j$ be distinct positive labels such that every probability other than $p_i$ is at most $p_j$. Put $x=v_i-v_j$ and $B(x)=\Phi(-x/\sqrt2)$. The [probability estimate](Run18ScoreOddsResult.lean) is

$$B(x)(1-Ne^{4-x})\le p_j\le B(x).$$

The [pointwise loss](Run18ScoreOddsDensity.lean) is bounded using one Gaussian tilt. Zeros and ties among the remaining labels are allowed. For small gaps the lower bound may be negative. Its purpose is the relative error as $x$ grows at fixed dimension.

[9 theorems](ScoreOdds18.tsv) · [audit](ScoreOdds18Audit.lean). Run `lake build ScoreOdds18` and `lake env lean ScoreOdds18Audit.lean`.

## Split maximizers beyond any fixed supercritical mass

Fix $N=c+2\ge3$ and $m>0$ strictly above the [limiting split threshold](Run18SplitGainResult.lean) for $c$. For all sufficiently small $u>0$, the [supercritical theorem](Run18OrderSplitResult.lean) applies to **every** $0<h\le\log 2$ with $M(u,h)\ge m$. There is no fixed upper bound on $M$. All maximizing laws have three distinct positive masses with multiplicities $(1,1,N-2)$.

The [count](Run18OrderSplitCount.lean) is $N(N-1)k$ where $k>0$ is the number of winning split parameters, obtained at the first complete layer. The proof does not settle $k=1$, the limiting threshold itself, or the subcritical region.

[7 theorems](OrderSplit18.tsv) · [audit](OrderSplit18Audit.lean). Run `lake build OrderSplit18` and `lake env lean OrderSplit18Audit.lean`.

## Transport of a Gaussian width maximizer to higher orders

Suppose a law with one leader and equal positive followers filling the entire alphabet maximizes Gaussian width at its own entropy at some order $a>1$. For every $u>a$, at this law's order-$u$ entropy the [entire maximizing set](Run18OrderMaxResult.lean) is exactly its permutation orbit. The hypothesis at $a$ allows other tied shapes.

For $N\ge3$ and $0<h\le\log 2$, the [two options](Run18OrderMaxOptions.lean) at any order above one are this equal-tail pattern and the three distinct positive values with multiplicities $(1,1,N-2)$. A higher-order split conclusion along the same candidate excludes an equal-tail winner at the lower order.

[7 theorems](OrderMax18.tsv) · [audit](OrderMax18Audit.lean). Run `lake build OrderMax18` and `lake env lean OrderMax18Audit.lean`.

## Strict comparison with an equal-tail law at a second order

The sharp cross-order entropy bounds are established in [Sakai and Iwata, Theorem 2, equations (252)–(253)](https://arxiv.org/pdf/1605.00019#page=23). This formalization treats the one-leader side for finite orders greater than one. It includes an explicit strictness argument outside the indicated class.

Let $q$ have one largest atom and equal positive masses in all other positions. If $H_a(p)=H_a(q)$ for $a>1$ and $p$ does not have that form, the [strict comparison](Run18OrderPeakResult.lean) gives $H_v(p)<H_v(q)$ for $1<v<a$ and $H_v(p)>H_v(q)$ for $v>a$. Zeros in $p$ are allowed. The proof combines a [strict leading-mass bound](Run18OrderPeakStrict.lean) with [two-point interpolation](Orbit12Chord.lean).

[6 theorems](OrderPeak18.tsv) · [audit](OrderPeak18Audit.lean). Run `lake build OrderPeak18` and `lake env lean OrderPeak18Audit.lean`.

## Counting genuine minimizing-support changes

For each fixed $N\ge2$ and all sufficiently small $u>0$, the [support theorem](Run18OrderCountResult.lean) counts entropies where two actual Gaussian minimizers have unequal positive support sizes. There are exactly $N-2$ such entropies in $(0,\log N)$. For each $r=2,\ldots,N-1$ the sizes $r$ and $r+1$ coexist at [exactly one entropy](Run18OrderCountUnique.lean), with no other sizes there.

At every interior entropy, the possible sizes are two plus the strict and weak prefix counts of the same ordered list. For $x<y$, every minimizing support size at $x$ is at most every minimizing support size at $y$, including all tied choices. No quantitative displacement rate or upper-extremum statement is included.

[7 theorems](OrderCount18.tsv) · [audit](OrderCount18Audit.lean). Run `lake build OrderCount18` and `lake env lean OrderCount18Audit.lean`.

## All minimizing laws over the full open entropy interval near order one

For every fixed dimension $N=n+1\ge2$ and every tolerance $\varepsilon>0$, the [global classification](Run18OrderOuterResult.lean) holds for all sufficiently small $u>0$. There is one strictly ordered list of $N-2$ transition entropies. Its $r$th member has normalized mass within $\varepsilon$ of $e\sqrt{r(r+1)}$. The same list works at **every** $0<h<\log N$.

Write $k=1+\#\{H_i<h\}$ and $l=1+\#\{H_i\le h\}$. The [profile](Run18TraceStairProfile.lean) consists of all feasible laws with a single largest mass and either $k$ or $l$ equal positive followers, with zeros elsewhere. If $k=l$ the labeled count is $N\binom{N-1}k$. Otherwise $l=k+1$ and the count is $N\binom Nl$. This gives an exact classification via implicit transition entropies. Neither a numerical order cutoff nor a displacement rate is asserted.

[8 theorems](OrderOuter18.tsv) · [audit](OrderOuter18Audit.lean). Run `lake build OrderOuter18` and `lake env lean OrderOuter18Audit.lean`.

## Both outer mass regions at small positive entropy

In fixed dimension $n+1$ with $n\ge1$, put $c_j=e\sqrt{j(j+1)}$ and $b_j=(c_j+c_{j+1})/2$. There exists $\eta>0$ such that for all sufficiently small $u>0$ the [endpoint classification](Run18OrderLevelResult.lean) holds simultaneously for every $0<h<\eta$.

If $M(u,h)\le b_0$, all minimizing laws form one binary orbit. If $M(u,h)\ge b_{n-1}$, they form one full orbit with a single largest mass and $n$ equal smaller masses. The [transfer argument](Run18OrderLevelMove.lean) changes order along a feasible endpoint law. The outer regions include their finite boundary levels, even when $n=1$ and these agree.

[7 theorems](OrderLevel18.tsv) · [audit](OrderLevel18Audit.lean). Run `lake build OrderLevel18` and `lake env lean OrderLevel18Audit.lean`.

## An explicit entropy bound for an upper-order crossing

Let $p$ be any finite law and $h=H_{1+u}(p)$, with $u>0$. The [power deficit estimate](Run18OrderUpperBound.lean) gives $1-\sum_i p_i^{1+v}\le (1+v)h$ for every $v>0$, independently of dimension.

For $0<u\le v$ suppose $D(w)>0$ for $0<w\le v$. If $0<x<M(u,h)$ and $h<xD(v)\rho(v)/(1+v)$, the [upper-order crossing](Run18OrderUpperResult.lean) gives some $u<w<v$ with $M(w,H_{1+w}(p))=x$. The entropy bound is explicit once the target and the upper endpoint are fixed.

[4 theorems](OrderUpper18.tsv) · [audit](OrderUpper18Audit.lean). Run `lake build OrderUpper18` and `lake env lean OrderUpper18Audit.lean`.

## Reaching a mass level at a smaller order

Fix a law on a nonempty finite alphabet with positive entropy $h$ at order $1+u$, where $u>0$. Suppose the normalizing factor $D(v)$ is positive throughout $0<v\le u$. For any positive target $x>M(u,h)$, the [lower-order crossing](Run18OrderPathResult.lean) supplies a $v$ strictly between zero and $u$ where $M(v,H_{1+v}(p))=x$.

The [escape estimate](Run18OrderPathEscape.lean) uses a strict upper bound below one on all atoms of this fixed law. The [continuity proof](Run18OrderPathContinuity.lean) allows zeros. Only existence of an interior crossing is asserted.

[9 theorems](OrderPath18.tsv) · [audit](OrderPath18Audit.lean). Run `lake build OrderPath18` and `lake env lean OrderPath18Audit.lean`.

## Transporting an extremal support along a fixed law

Fix a finite dimension $n+1$ with $n\ge 1$. Suppose a law minimizes Gaussian width at its own Rényi entropy for order $1+v$. At its entropy for another order $1+u$, every minimizer has a [follower count](Run18OrderMoveMove.lean) at most the original count if $0<v<u$ and at least that count if $0<u<v$, provided the laws have one leader and equal followers.

When the new entropy lies in $(0,\log 2)$ all minimizers have this form. The [endpoint theorem](Run18OrderMoveResult.lean) transports the entire binary class to higher orders and the full class to lower orders, giving a single permutation orbit in each case. Entropy is evaluated afresh on the fixed law at each order.

[5 theorems](OrderMove18.tsv) · [audit](OrderMove18Audit.lean). Run `lake build OrderMove18` and `lake env lean OrderMove18Audit.lean`.

## A single crossing as the Rényi order varies

Take two fixed laws on a finite alphabet, each with one leader and equal positive followers. Suppose their follower counts satisfy $0<k<l$ and their entropies agree at $1+u>1$. The [order comparison](Run18OrderGapResult.lean) gives strictly lower entropy for the narrower law at every order in $(1,1+u)$ and strictly higher entropy at every order above $1+u$. Zeros outside the two supports are allowed.

The proof uses the [nested masses](Run18OrderGapNested.lean) at the original order, then compares powers with their chord. There is no smallness assumption on $u$. The laws stay fixed when the order changes.

[12 theorems](OrderGap18.tsv) · [audit](OrderGap18Audit.lean). Run `lake build OrderGap18` and `lake env lean OrderGap18Audit.lean`.

## Support order for arbitrary choices of minimizers

For every fixed finite dimension $n+1$ with $n\ge1$, on a fixed compact set of positive normalized masses and for all sufficiently small $u>0$, the [support theorem](Run18TraceSupportResult.lean) works directly with cardinalities of positive supports. For $h_1<h_2$ every minimizing law at $h_1$ has support size at most that of every minimizing law at $h_2$.

The [exact set of sizes](Run18TraceSupportExplicit.lean) is obtained by counting the ordered transition entropies strictly below and weakly below the input, then adding two. This includes the leader and the initial follower. There is no choice of a preferred optimizer at ties. This result is local to the compact range in normalized mass.

[5 theorems](TraceSupport18.tsv) · [audit](TraceSupport18Audit.lean). Run `lake build TraceSupport18` and `lake env lean TraceSupport18Audit.lean`.

## Count lower transitions on a prescribed interval

Fix a dimension $n+1$ and a closed interval $[x,y]\subset(0,\infty)$ whose endpoints avoid the limiting cuts. The [event set](Run18TraceIntervalSet.lean) consists of entropy values in that normalized range at which two global minimizers have different support sizes.

For every $\varepsilon>0$ and all sufficiently small $u>0$, the [bijection theorem](Run18TraceIntervalResult.lean) identifies this set with the indices $1\le j<n$ satisfying $x<e\sqrt{j(j+1)}<y$. The actual normalized mass lies strictly inside the interval, within $\varepsilon$ of the predicted cut. The proof uses [simultaneous endpoint separation](Run18TraceIntervalSafe.lean) and retains the two adjacent minimizing shapes. No displacement rate is assumed or proved here.

[7 theorems](TraceInterval18.tsv) · [audit](TraceInterval18Audit.lean). Run `lake build TraceInterval18` and `lake env lean TraceInterval18Audit.lean`.

## Exact lower transitions in the critical regime

Fix $n\ge1$ and a compact $J\subset (0,\infty)$ of normalized masses. For every $\varepsilon>0$ and all sufficiently small $u=\alpha-1>0$, the [classification theorem](Run18TraceStairResult.lean) provides a single increasing list $H_1,\ldots,H_{n-1}$ of actual ties in dimension $n+1$. Each $M(u,H_j)$ is within $\varepsilon$ of $e\sqrt{j(j+1)}$. At every entropy with $M(u,h)\in J$, the complete list of optimal **support sizes** for the minimum is

$$
2+\#\{j:H_j<h\},\qquad 2+\#\{j:H_j\le h\}.
$$

Coincident counts give a single size. Distinct counts occur exactly at the listed ties and differ by one. Every minimizer has a single large mass and equal positive followers on its support. The [profile theorem](Run18TraceStairProfile.lean) gives the entire set of labelled laws and its cardinality. The [order theorem](Run18TraceStairOrder.lean) compares every choice at smaller entropy to every choice at larger entropy in the prescribed range. Both the smallness threshold and the transition entropies are specified existentially. The displacement rate and the upper transition require separate proofs.

[12 theorems](TraceStair18.tsv) · [audit](TraceStair18Audit.lean). Run `lake build TraceStair18` and `lake env lean TraceStair18Audit.lean`.

## Recovering support counts from ordered transition entropies

For a strictly increasing list $H$ of adjacent cuts, let $r_-=1+\#\{i:H_i<h\}$ and $r_+=1+\#\{i:H_i\le h\}$. These count the small entries. Add one more to get the support size including the leader.

The [deterministic result](Run18TraceRankResult.lean) assumes the [adjacent comparisons](Run18TraceRankSides.lean) agree with $H$ and that a valid pair of minimizing rows is known to exist. It proves that pair is $(r_-,r_+)$. The [bracket](Run18TraceRankBracket.lean) uses strict comparisons with the two neighbors when available. The [count at a tie](Run18TraceRankIndex.lean) retains both rows. The next step is to prove the hypotheses simultaneously for an entire compact range.

[7 theorems](TraceRank18.tsv) · [audit](TraceRank18Audit.lean). Run `lake build TraceRank18` and `lake env lean TraceRank18Audit.lean`.

## Single crossing for every fixed pair of one-leader branches

Let $W_r(1+u,h)$ denote the width of the law with one large entry and $r$ equal smaller entries. For any fixed $1\le r<s$ and compact $J\subset(0,\infty)$, there exists $\delta>0$ such that the following holds for $0<u<\delta$. Take $h_1<h_2$ with both normalized masses in $J$. If $W_s\le W_r$ at $h_1$, then $W_s<W_r$ at $h_2$. In particular there is [at most one equality](Run18TraceCrossResult.lean), even for nonadjacent counts. If equality occurs, the smaller count has strictly smaller width below the tie and the larger count has strictly smaller width above it, within the specified domain.

Write $m_*=e\sqrt{rs}$ and $A=2c\log(s/r)>0$. For the centered difference $Z_r-Z_s$, the [value limit](Run18TraceCrossValue.lean) is $A m\log(m/m_*)$. A hypothetical pair in reversed order would force both limiting masses to equal $m_*$. The [limiting slope](Run18TraceCrossSlope.lean) there is $A$, which [excludes the reversal](Run18TraceCrossExclude.lean). [Compactness](Run18TraceCrossUniform.lean) makes the assertion uniform. The threshold is existential. An equality between nonadjacent branches need not be optimal.

[17 theorems](TraceCross18.tsv) · [audit](TraceCross18Audit.lean). Run `lake build TraceCross18` and `lake env lean TraceCross18Audit.lean`.

## Slopes in the normalized entropy coordinate

For $n\ge1$ followers of equal mass and $0<h<\log 2$, the [chart](Run18TraceChartExact.lean) recovers the law from its entropy. The common scaled mass is strictly increasing in $h$ and tends to $m/n$ when $M\to m>0$ and $u=\alpha-1\downarrow0$.

For two strictly ordered entropy paths at the same order, both with $M\to m>0$, the [secant of the centered branch with respect to $M$](Run18TraceChartResult.lean) tends to $c\log^2(m/n)$. The [exact ratio](Run18TraceChartRatio.lean) cancels the mass increment before the limit, allowing arbitrarily short secants. The claim is about the centered value at two entropy inputs.

[10 theorems](TraceChart18.tsv) · [audit](TraceChart18Audit.lean). Run `lake build TraceChart18` and `lake env lean TraceChart18Audit.lean`.

## Secants of the exact centered Gaussian width

Fix a positive follower count. For every pair of strictly ordered mass parameters tending to the same $v>0$ as $u=\alpha-1\downarrow0$, the [secant slope of the centered width per follower](Run18TraceTransferResult.lean) converges to $c(\log v)^2$. This holds even when the gap shrinks faster than the error of the binary approximation.

The [entropy limit for arbitrary profiles](Run18TraceTransferMass.lean) brings nearby paths into the range of the overlap theorem. The resulting [error](Run18TraceTransferGap.lean) is $o(K^{-3})$. A [curvature bound](Run18TraceTransferWindow.lean) on an enlarged interval then transfers the smooth slope to the genuine width. These slopes are in the scaled follower mass variable.

[7 theorems](TraceTransfer18.tsv) · [audit](TraceTransfer18Audit.lean). Run `lake build TraceTransfer18` and `lake env lean TraceTransfer18Audit.lean`.

## Limit of the derivative of the binary upper bound

Keep the exact entropy charge of the full distribution when replacing the width by the sum of binary widths. The [derivative](Run18TraceScaleDerivative.lean) of the resulting centered upper bound, per follower, consists of the inverse-tail term and a correction due to the leader. The [correction vanishes](Run18TraceScaleError.lean) as $u=\alpha-1\downarrow0$ along every mass path tending to $v>0$.

The [limiting derivative](Run18TraceScaleResult.lean) is $c(\log v)^2$, with $c=(\zeta-1/2)/2$. The [auxiliary length](Run18TraceScaleShift.lean) $K^{-3}$ tends to zero and absorbs the curvature coefficient on fixed positive intervals. This calculation concerns the smooth upper bound.

[9 theorems](TraceScale18.tsv) · [audit](TraceScale18Audit.lean). Run `lake build TraceScale18` and `lake env lean TraceScale18Audit.lean`.

## Slopes and curvature of the entropy charge

Write $u=\alpha-1$ and let $y$ denote the rescaled mass of each of $n\ge1$ followers. The [charge per follower](Run18TraceLawCost.lean) is [strictly increasing](Run18TraceChargeOrder.lean) on the physical mass interval for every $u>0$. Its derivative is $(1-n\rho y)^u-(\rho y)^u$. For $0<u\le1$ its [second derivative](Run18TraceChargeCurvature.lean) lies between $-2/y$ and zero.

As $u\downarrow0$, for any two ordered mass parameters tending to the same positive number, the [secant slope](Run18TraceChargeResult.lean) converges to $1-\exp(-\zeta)>0$. There is no lower bound on their separation. The corresponding limit for the Gaussian objective requires additional estimates.

[17 theorems](TraceCharge18.tsv) · [audit](TraceCharge18Audit.lean). Run `lake build TraceCharge18` and `lake env lean TraceCharge18Audit.lean`.

## Exact one-leader profiles in a common mass coordinate

For $n$ followers of equal mass $\rho y$, put the remaining probability on a single leader. The [admissible interval](Run18TraceLawRange.lean) eventually contains every fixed compact subinterval of $(0,\infty)$ as the order tends to one from above. On that interval the [scaled width](Run18TraceLawCost.lean) before centering is concave. The [centered profile](Run18TraceLawResult.lean) lies below a binary approximation with an exact expression for the discrepancy.

The [identities](Run18TraceLawProfile.lean) convert the charge per follower to the normalized entropy variable and the centered width per follower to the original branch value after a common affine transformation. For positive centering scale $K$, comparison at fixed entropy is preserved across different follower counts. No differentiability of the original width is assumed.

[22 theorems](TraceLaw18.tsv) · [audit](TraceLaw18Audit.lean). Run `lake build TraceLaw18` and `lake env lean TraceLaw18Audit.lean`.

## A secant estimate for transferring a smooth approximation

This is an auxiliary real analysis argument. Suppose $V=A-B$ with $A$ concave and $B''\ge-D$. Bound $V$ from above by a differentiable function $U$. On $x<y$, extend the interval by $\delta>0$ at one end at a time. The [two-sided estimate](Run18SecantBounds.lean) controls the slope of $V$ by the two longer secants of $U$, with errors bounded by $D\delta$ and the endpoint discrepancy divided by $\delta$. The estimate has no inverse power of $y-x$ on the error side.

The [limit theorem](Run18SecantResult.lean) permits arbitrarily fast coalescence of the endpoints when $D\delta\to0$, the approximation error along nearby paths is $o(\delta)$, and the derivatives of $U$ converge along those paths. The [local hypotheses](Run18SecantWindow.lean) are explicit. This general argument alone does not prove uniqueness of any Gaussian transition.

[14 theorems](Secant18.tsv) · [audit](Secant18Audit.lean). Run `lake build Secant18` and `lake env lean Secant18Audit.lean`.

## A two-candidate decision including the lower transition windows

Fix any compact $K\subset(0,\infty)$ and tolerance $\varepsilon>0$. A [single sufficiently small order bound](Run18TailZoneResult.lean) now covers **all** $M\in K$. With $n$ tail coordinates, let $c_j=e\sqrt{j(j+1)}$, $b_j=(c_j+c_{j+1})/2$, and $r$ be the lower integer decision at $M$. Put $d=r-1$ if $M<b_{r-1}$ and $d=r$ otherwise. This [direct lookup](Run18TailZoneFind.lean) identifies the only possible window.

If $1\le d<n$, $b_{d-1}<M<b_d$ and $|M-c_d|<\varepsilon$, [compare](Run18TailZoneDecision.lean) the two exact widths for $d$ and $d+1$ followers, keeping all minimizers. Otherwise keep $r$. The output determines both the [entire labelled set and its size](Run18TailZoneCount.lean). Exact profile comparisons may involve implicit real functions. The proof gives no effective cutoff in $\beta$.

[15 theorems](TailZone18.tsv) · [audit](TailZone18Audit.lean). Run `lake build TailZone18` and `lake env lean TailZone18Audit.lean`.

## Simultaneous ties of all adjacent minimizing supports

Fix the ambient dimension $N\ge3$. For **every** tolerance $\varepsilon>0$ there is a common $\delta>0$ such that, for every $0<\beta<\delta$, one can choose $N-2$ [strictly increasing entropies](Run18TailTieResult.lean) in $(0,\log 2)$. At the $r$-th of them the current $M$ is within $\varepsilon$ of $e\sqrt{r(r+1)}$. There are exactly two minimizing orbits, with a single leader and $r$ or $r+1$ equal positive followers. Their [disjoint union](Run18TailTieAll.lean) contains [exactly](Run18TailTieCount.lean) $N\binom{N}{r+1}$ labelled distributions.

[Disjoint windows](Run18TailTieWindow.lean) and strict monotonicity of $M$ in entropy separate the selected ties. This proves at least $N-2$ distinct ties. It does not yet prove the upper bound on their number, the displacement rate in Corollary 30, or a statement about the maximizing transition.

[16 theorems](TailTie18.tsv) · [audit](TailTie18Audit.lean). Run `lake build TailTie18` and `lake env lean TailTie18Audit.lean`.

## A genuine tie between two successive minimizing supports

For order $a>1$ the [one-leader profile](Run18TailBranchProfile.lean) for a fixed positive follower count is continuous in entropy on $(0,\log 2)$. It gives the [original width](Run18TailBranchFeasible.lean) after any placement of its masses, including zero padding. If only two counts can minimize, [comparing these two widths](Run18TailBranchPair.lean) gives a necessary and sufficient test, including equality.

Choose two positive regular values $x<y$ of $M$ with consecutive lower decisions $r,r+1$. For all sufficiently small $\beta$, the [interval theorem](Run18TailBranchInterval.lean) excludes every other count throughout $[x,y]$. The [crossing theorem](Run18TailBranchResult.lean) gives an entropy with $M\in(x,y)$ at which both counts minimize. This proves existence without assuming the crossing is unique.

[15 theorems](TailBranch18.tsv) · [audit](TailBranch18Audit.lean). Run `lake build TailBranch18` and `lake env lean TailBranch18Audit.lean`.

## Exact multiplicities above the upper transition

In ambient dimension $n=c+2$ with $c\ge1$, take any compact subset of the positive $M$-axis strictly above the upper transition of Theorem 29. For sufficiently small $\beta$, every maximizing distribution has full support and exactly three positive levels in decreasing order, with multiplicities $(1,1,c)$. The [persistence argument](Run18TailSplitNear.lean) gives a strict leader after deleting the largest coordinate, even for vanishing errors in the centered objective. The [exact multiplicity theorem](Run18TailSplitShape.lean) for true optimizers also uses the three-value bound.

The [uniform count](Run18TailSplitResult.lean) is $n(n-1)k$, where $k\ge1$ is the winning parameter count in that one row, computed by the [first complete layer](Run18TailSplitLayer.lean). The proof allows ties within the row. Proving $k=1$ uniformly, treating the constant side and locating the actual crossing remain separate questions.

[14 theorems](TailSplit18.tsv) · [audit](TailSplit18Audit.lean). Run `lake build TailSplit18` and `lake env lean TailSplit18Audit.lean`.

## A uniform support formula and the number of labelled minima

For any compact $K\subset(0,\infty)$ avoiding the lower transitions in dimension $d+1$, the [uniform theorem](Run18TailRegionResult.lean) supplies a single $\delta>0$ for all $0<\beta<\delta$ and all entropies with $M\in K$. Use the **current** $M$ in $r=\min(d,\lceil(\sqrt{1+4(M/e)^2}-1)/2\rceil)$. Every minimizing law has support size $1+r$, with one leader and equal positive followers. The [number of labelled minima](Run18TailRegionCount.lean) is exactly $(d+1)\binom{d}{r}$.

An [interval version](Run18TailRegionBand.lean) allows lower transitions inside a closed positive interval with regular endpoints. Every optimal follower count lies between the integer decisions at the two endpoints. The uniform threshold is existential.

[15 theorems](TailRegion18.tsv) · [audit](TailRegion18Audit.lean). Run `lake build TailRegion18` and `lake env lean TailRegion18Audit.lean`.

## Exact minimizing multiplicities at the lower transitions of Theorem 29

Fix the ambient dimension $d+1\ge2$ and suppose $\beta\to0^+$, $M\to m>0$. Write $r=\min(d,\lceil(\sqrt{1+4(m/e)^2}-1)/2\rceil)$. Away from $m=e\sqrt{j(j+1)}$ for $1\le j<d$, the [exact minimum criterion](Run18TailFlatResult.lean) eventually holds for **every** law on the prescribed entropy fiber. It minimizes precisely when there is one largest atom, $r$ equal smaller positive atoms and $d-r$ zeros. All minima form [a single permutation orbit](Run18TailFlatOrbit.lean).

The [two-mass theorem below $\log 2$](Run18TailFlatPattern.lean) and [exact deletion identity](Run18TailFlatDelete.lean) rule out additional positive atoms converging to zero. The [finite-label argument](Run18TailFlatFilter.lean) transfers the limiting integer comparison to the exact support. At a limiting transition of index $j$, the number of positive followers must eventually be $j$ or $j+1$. This restriction alone does not prove a tie or locate the finite-order transition.

[17 theorems](TailFlat18.tsv) · [audit](TailFlat18Audit.lean). Run `lake build TailFlat18` and `lake env lean TailFlat18Audit.lean`.

## Leading term of the difference between the two widths

Fix the ambient dimension $d+1$, and let $\beta\to 0^+$ with $M\to m>0$. The centered [minimum](Run18TailAnswerMinimum.lean) and [maximum](Run18TailAnswerMaximum.lean) tend to $c F_{\min}(m)$ and $c F_{\max}(m)$ respectively, with $c=(\zeta-1/2)/2$. Both formulas apply at ties. In [dimension two](Run18TailAnswerBinary.lean) the limits agree.

For $d\ge2$ the [coefficient](Run18TailAnswerCoefficient.lean) $C_d(m)=c(F_{\max}(m)-F_{\min}(m))$ is strictly positive. The [ratio theorem](Run18TailAnswerResult.lean) gives the asymptotic equivalent $W_{\max}-W_{\min}\sim C_d(m)\rho/K^{3/2}$ for the original widths. It does not require a choice of maximizing or minimizing law or a rate of convergence for $M$.

[14 theorems](TailAnswer18.tsv) · [audit](TailAnswer18Audit.lean). Run `lake build TailAnswer18` and `lake env lean TailAnswer18Audit.lean`.

## Transfer to the limiting optimizer sets

Suppose $\beta\to0^+$ and $M\to m>0$ in a fixed finite dimension. Delete any largest probability and divide the others by $\rho$. For **either** extremum, every limit of the resulting tail vectors optimizes $F(y)=\sum_i f(y_i)$ on $\sum_i y_i=m$, $y_i\ge0$. The [explicit classifications](Run18TailTransferClass.lean) include the two adjacent support sizes at a lower transition and the equal or split profiles at an upper transition.

The [recovery theorem](Run18TailTransferRecover.lean) realizes every feasible limiting vector together with its centered score on the exact entropy fibers. The [limit comparison](Run18TailTransferLimit.lean) also applies to approximate optimizers with vanishing additive error in centered units, equivalently width error $o(\rho/K^{3/2})$. Their [scores converge](Run18TailTransferScore.lean) without choosing a subsequence and the [tails approach the limiting optimizer set](Run18TailTransferResult.lean) in the maximum norm, including at ties.

This verifies the limit-point assertion of Theorem 29. Exact finite-order multiplicities, uniqueness and transition shifts require additional estimates.

[15 declarations](TailTransfer18.tsv) · [audit](TailTransfer18Audit.lean). Run `lake build TailTransfer18` and `lake env lean TailTransfer18Audit.lean`.

## Uniform approximation of the exact constrained width

Let $W(p)$ be the Gaussian width, $H_{1+\beta}(p)=h$, $B=(1-e^{-\beta h})/\rho$, and $c=(\zeta-1/2)/2$. At positive $K$ the centered score

$$Z(p)=K^{3/2}\left(\frac{W(p)}{\rho}-R\frac B{1+\beta}\right)$$

[preserves order](Run18TailWidthBase.lean). Delete any largest coordinate and divide the others by $\rho$ to get $y$. Put $F(y)=\sum_i f(y_i)$. For $\beta\to0^+$ and $M\to m>0$, the [exact decomposition](Run18TailWidthIdentity.lean) gives

$$Z(p)-cF(y)\to0$$

[uniformly over every fixed-dimensional entropy fiber](Run18TailWidthFixed.lean). For each $a<1/6$ the [error divided by the original dimension](Run18TailWidthUniform.lean) tends to zero uniformly for all $n\le e^{aK}$. The latter includes [moving dimensions](Run18TailWidthAverage.lean) with $\beta\log n\to\ell<\zeta/6$.

For two laws on the same fiber in fixed dimension with limiting tails $v,w$, the [scaled width difference](Run18TailWidthCompare.lean) $K^{3/2}(W(p)-W(q))/\rho$ tends to $c(F(v)-F(w))$. A [strict comparison](Run18TailWidthResult.lean) thus transfers to all sufficiently small order increments along the path. This implication alone leaves limiting ties unresolved.

[14 declarations](TailWidth18.tsv) · [audit](TailWidth18Audit.lean). Run `lake build TailWidth18` and `lake env lean TailWidth18Audit.lean`.

## Uniform control of the entropy and overlap corrections

Let $E$ be the excess charge and write $L=1-e^{-\zeta}$. In the scaled score the entropy correction is $A=K^{3/2}R E/(1+\beta)$. When the omitted mass satisfies $(1-p_j)/\rho\to m$ on the entropy fiber, the [precise limit](Run18TailCorrectLimit.lean) is

$$A/(K\rho)\to \zeta m^2/L.$$

Suppose now $M\to m>0$ and $j$ is a largest coordinate. For every fixed integer $q\ge0$, [the entropy correction](Run18TailCorrectUniform.lean) satisfies $K^q A\to0$ uniformly across **all** finite dimensions. Let $D$ denote the sum of the binary widths of the other coordinates minus the Gaussian width. The [overlap estimate](Run18TailCorrectAlphabet.lean) and [combined estimate](Run18TailCorrectResult.lean) give, for every fixed $a<1/6$,

$$ K^q K^{3/2}D/\rho\to0,\qquad K^q(A-K^{3/2}D/\rho)\to0$$

uniformly over all feasible laws of dimension $n\le e^{aK}$.

[17 declarations](TailCorrect18.tsv) · [audit](TailCorrect18Audit.lean). Run `lake build TailCorrect18` and `lake env lean TailCorrect18Audit.lean`.

## Leading coefficient of the entropy remainder

Choose any coordinate $p_j=x$ of a probability vector with $H_{1+\beta}=h$. Write $y_i=p_i/\rho$ for $i\ne j$, and let $C$ be the single-coordinate entropy charge. The [exact excess](Run18TailChargeIdentity.lean) is

$$E=\sum_{i\ne j}C(y_i)-\frac{1-e^{-\beta h}}{\rho}
=\frac{x^{1+\beta}-1+(1+\beta)(1-x)}{\rho}.$$

For $0<\beta\le1$ we get $0\le E\le\beta(1-x)^2/\rho$. If $x>0$, put $s=(1-x)/\rho$. Then [the two-sided estimate](Run18TailChargeResult.lean) gives

$$\frac{1+\beta}2s^2\le\frac E{\beta\rho}\le\frac{1+\beta}{2x}s^2.$$

The underlying [scalar estimate](Run18TailChargeLimit.lean) works at any shrinking positive scale. In particular if $\beta\to0^+$ and $s\to m$, then $E/(\beta\rho)\to m^2/2$. For a largest coordinate this applies when $M\to m>0$ and $\beta\log n\to0$, even on [moving finite alphabets](Run18TailChargePath.lean). The proof also covers $s=0$.

[18 declarations](TailCharge18.tsv) · [audit](TailCharge18Audit.lean). Run `lake build TailCharge18` and `lake env lean TailCharge18Audit.lean`.

## Uniform convergence including all zero faces

Write $c=(\zeta-1/2)/2>0$. For $\beta\to0^+$, the centered binary objective satisfies $U(y)\to c f(y)$ [uniformly on every fixed interval](Run18TailUniformClosed.lean) $[0,M]$. A short interval at zero uses the endpoint estimate. On the rest, a [mean value bound](Run18TailUniformIncrement.lean) controls the increment of the error. Thus

$$\sum_{i=1}^d U(y_i)\longrightarrow c\sum_{i=1}^d f(y_i)$$

[uniformly on the whole box](Run18TailUniformResult.lean) $[0,M]^d$ for each fixed $d$. We also prove [convergence along moving vectors](Run18TailUniformPath.lean).

For any $\epsilon>0$, eventually the [weighted error bound](Run18TailUniformWeighted.lean) holds simultaneously in all finite dimensions, for all nonnegative weights and points in the box

$$\left|\sum_i w_i U(y_i)-c\sum_i w_i f(y_i)\right|\le \epsilon\sum_i w_i.$$

The [average error](Run18TailUniformAverage.lean) therefore tends to zero even with growing dimension and varying positive total weight. This step concerns the centered binary objective. Comparison with the exact constrained Gaussian width requires the entropy and overlap errors.

[13 declarations](TailUniform18.tsv) · [audit](TailUniform18Audit.lean). Run `lake build TailUniform18` and `lake env lean TailUniform18Audit.lean`.

## The centered binary objective at zero mass

For $\rho=e^{-K}$, $R=X(K)/(1-e^{-\beta K})$, and the binary profile $w$, define

$$C(y)=(1+\beta)y-\rho^\beta y^{1+\beta},\qquad
U(y)=K^{3/2}\left(\frac{w(\rho y)}{\rho}-R\frac{C(y)}{1+\beta}\right).$$

For $\beta>0$ the [derivative](Run18TailCostDerivative.lean) on $0<\rho y<1$ is $T_\beta(-\log y)$. The [endpoint comparison](Run18TailCostEndpoint.lean) uses Cauchy's mean value theorem with $f(y)=y((\log y-1)^2+1)$, $f(0)=0$. Eventually as $\beta\to0^+$,

$$|U(y)|\le \tfrac{\zeta+4}2 f(y)\qquad (0\le y\le e^{-1}).$$

Along any nonnegative path $y\to0$, [the value tends to zero](Run18TailCostResult.lean). The error relative to $cf(y)$, $c=(\zeta-1/2)/2$, is uniformly small on a sufficiently short interval starting at zero.

[23 declarations](TailCost18.tsv) · [audit](TailCost18Audit.lean). Run `lake build TailCost18` and `lake env lean TailCost18Audit.lean`.

## An envelope down to arbitrarily small masses

Let $K,D,T_\beta$ be as above in the critical scaling. For every moving width $r\ge0$ with $r/K\to0$ we have, eventually and simultaneously,

$$K^{3/2}|D''(t)|\le \zeta+2\quad (t\ge K-r),\qquad
 |T_\beta(h)|\le |h|+\tfrac{\zeta+2}2 h^2\quad(h\ge-r).$$

The [curvature argument](Run18TailEnvelopeBand.lean) combines a moving left interval with [the full right half-line](Run18TailEnvelopeHalf.lean). The [logarithmic bound](Run18TailEnvelopeGrowth.lean) covers $0<y\le e^r$ with $h=-\log y$. In particular, [at the small end](Run18TailEnvelopeResult.lean),

$$|T_\beta(-\log y)|\le\tfrac{\zeta+4}2(\log y)^2\qquad(0<y\le e^{-1}).$$

The constants are explicit. The small-order threshold here is qualitative.

[16 declarations](TailEnvelope18.tsv) · [audit](TailEnvelope18Audit.lean). Run `lake build TailEnvelope18` and `lake env lean TailEnvelope18Audit.lean`.

## The centered derivative at a moving point

With $K,D$ as in the centering estimate, set $T_\beta(h)=K^{3/2}D(K+h)$ and $c=(\zeta-1/2)/2$. As $\beta\to0^+$, for every $h/K\to0$ the [weighted error](Run18TailTaylorWeighted.lean) satisfies

$$\frac{T_\beta(h)-c h^2}{1+h^2}\to0.$$

The [exact remainder](Run18TailTaylorExact.lean) applies to either sign and to zero increments. The [moving-point formula](Run18TailTaylorRelative.lean) gives a vanishing linear coefficient and a quadratic coefficient converging to $c$. For $h=-\log y$ the [absolute error](Run18TailTaylorResult.lean) tends to zero along any path in a compact positive interval. The weighted conclusion allows $|\log y|=o(K)$, even for paths to zero. The endpoint estimate still needs a separate argument.

[19 declarations](TailTaylor18.tsv) · [audit](TailTaylor18Audit.lean). Run `lake build TailTaylor18` and `lake env lean TailTaylor18Audit.lean`.

## Cancellation at the critical center

Let $\zeta>1$ solve $e^\zeta=1+2\zeta$. For $\beta\to0^+$ put

$$K=\zeta/\beta-\frac{\log(4\pi\zeta/\beta)-1}{2\zeta-1},\quad
R=\frac{X(K)}{1-e^{-\beta K}},\quad D(k)=X(k)-R(1-e^{-\beta k}).$$

Here $\Phi(-X(k)/\sqrt2)=e^{-k}$. We prove [exact centering](Run18CenterErrorDefect.lean) $D(K)=0$ for $K,\beta>0$, [vanishing slope after rescaling](Run18CenterErrorSlope.lean) and [the curvature limit](Run18CenterErrorResult.lean)

$$K^{3/2}D'(K)\to0,\qquad K^{3/2}D''(k)\to\zeta-1/2\quad(k/K\to1).$$

The [exact residual identity](Run18CenterErrorIdentity.lean) retains both the exponential remainder and the change of logarithm. The limits allow arbitrary filters, including oscillating paths. This verifies the centering step in Theorem 29.

[21 declarations](CenterError18.tsv) · [audit](CenterError18Audit.lean). Run `lake build CenterError18` and `lake env lean CenterError18Audit.lean`.

## Quantile expansion with its logarithmic constant

Let $X(k)$ satisfy $\Phi(-X(k)/\sqrt2)=e^{-k}$ for $k>0$ and put $s(x)=\varphi(-x/\sqrt2)/(\sqrt2\,\Phi(-x/\sqrt2))$. The [inverse-tail limits](Run18QuantileLawResult.lean) give, as $k\to\infty$,

$$X(k)/\sqrt k\to2,\qquad \sqrt k\,X'(k)\to1,\qquad
(\sqrt k)^3 X''(k)\to-1/2,$$

$$X(k)s(X(k))=2k-\log(4\pi k)+1+o(1).$$

The proof uses [an exact remainder identity](Run18QuantileLawIdentity.lean) and the [derivatives](Run18QuantileLawSlope.lean) of the inverse of the negative log cdf. It also proves [the binary profile derivative](Run18QuantileLawBinary.lean) $w'(p)=X(-\log p)$ on $(0,1)$ and [continuity at zero](Run18QuantileLawZero.lean). These are auxiliary estimates for Theorem 29.

[35 declarations](QuantileLaw18.tsv) · [audit](QuantileLaw18Audit.lean). Run `lake build QuantileLaw18` and `lake env lean QuantileLaw18Audit.lean`.

## When the binary error is negligible on an expanding alphabet

Write $D=B-W(p)$ relative to a largest coordinate, and $\rho=e^{-k_0}$. Suppose $\beta\to0^+$ and $M\to m>0$. For any fixed integer $q\ge0$ and real $a,r$ with $2a+r<4/3$, [the normalized error](Run18StarDecayUniform.lean) satisfies

$$k_0^q D/\rho^r\longrightarrow0$$

uniformly over all feasible laws in all dimensions $n\le e^{a k_0}$. If $\beta\log n\to c$, the [corresponding condition](Run18StarDecayPath.lean) is $2c/\zeta+r<4/3$. In particular [division by the critical radius](Run18StarDecayResult.lean) is allowed for $c<\zeta/6$, with any fixed polynomial weight. In fixed dimension every $r<4/3$ works. These are sufficient conditions. No converse at the boundary is asserted.

[11 declarations](StarDecay18.tsv) · [audit](StarDecay18Audit.lean). Run `lake build StarDecay18` and `lake env lean StarDecay18Audit.lean`.

## A uniform binary approximation in the critical window

Let $B$ be the binary sum relative to label $j$ and $D=B-W(p)$. If $1-p_j\le x\le\Phi(-1)$ and $x>0$, then for $s$ other active labels and $P=s(s-1)$ the [probability bound](Run18StarPowerProbability.lean) gives

$$D^6\le 52488\,P^6x^8\log(1/x),\qquad
0\le D\le 7P x^{5/4}.$$

The [second estimate](Run18StarPowerHolder.lean) follows without any inverse cdf. In the critical window $\beta\to0^+$ and $M\to m>0$, a [common cutoff](Run18StarPowerWindow.lean) works for all finite alphabet sizes $n$ and all feasible laws with $j$ largest. In particular

$$D^6\le 52488\,n^{12}(m+1)^8\rho^8 k_0,\qquad
D\le 7n^2(m+1)^{5/4}\rho^{5/4}.$$

The [binary sum with all trailing coordinates](Run18StarPowerBinary.lean) includes zero coordinates. This proves the binary approximation step in Theorem 29. The critical expansion of that sum and the passage to the limiting objective remain to be linked.

[17 declarations](StarPower18.tsv) · [audit](StarPower18Audit.lean). Run `lake build StarPower18` and `lake env lean StarPower18Audit.lean`.

## An explicit bound from one atom probability

For $L>0$ and $p_j\ge\Phi(L/\sqrt2)$ let $s$ count the positive coordinates other than $j$. The [binary approximation](Run18StarRateResult.lean) satisfies

$$0\le \sum_{i\ne j,\ p_i>0}\sqrt2\,\varphi(\Phi^{-1}(p_i))-W(p)
\le s(s-1)\,\frac{3}{2e L}e^{-L^2/3}.$$

[Winning at $j$](Run18StarRatePrice.lean) implies a price gap of at least $L$ against each active competitor. Two Gaussian differences sharing the same reference have a sum with [exponential moment](Run18StarRateTriple.lean) $e^{3t^2}$. The [pairwise estimate](Run18StarRatePair.lean) uses $t=L/3$ and bounds the expected overlapping gain directly. The right side vanishes for $s\le1$.

[15 declarations](StarRate18.tsv) · [audit](StarRate18Audit.lean). Run `lake build StarRate18` and `lake env lean StarRate18Audit.lean`.

## A two-sided comparison with binary Gaussian problems

Fix any law on a finite alphabet and any active reference label $j$. Write $S=\{i\ne j:p_i>0\}$ and $B=\sum_{i\in S}\sqrt2\,\varphi(\Phi^{-1}(p_i))$. The [upper bound](Run18StarBoundUpper.lean) $W(p)\le B$ follows by optimizing the separate binary prices.

For any minimizing price $c$ on the active face, put $a_i=(Z_i-Z_j-c_j+c_i)_+$. The [error bound](Run18StarBoundResult.lean) is

$$0\le B-W(p)\le \mathbb E\sum_{i\in S}\sum_{k\in S\setminus\{i\}}\min(a_i,a_k).$$

The pairs are ordered. [The pointwise estimate](Run18StarBoundOverlap.lean) retains the largest gain and charges all others to overlaps. This includes a one-point support, with both sums empty. No entropy restriction is needed. The decay rate for this error in Theorem 29 is a separate step.

[15 declarations](StarBound18.tsv) · [audit](StarBound18Audit.lean). Run `lake build StarBound18` and `lake env lean StarBound18Audit.lean`.

## All attainable tail mass limits for a varying alphabet

Let $\beta\to0^+$ and $M\to m>0$ in the critical window. Designate a largest atom, let $x$ be the remaining mass and allow the remaining number of labels $N\ge1$ to vary. Put $A=\limsup N^{-\beta}$. Then [the set of limits of $x/\rho$](Run18TailSpectrumRange.lean) along the given filter, over families satisfying the exact entropy constraint eventually, is

$$\left[\frac{m(1-e^{-\zeta})}{1-A e^{-\zeta}},\,m\right].$$

The [construction](Run18TailSpectrumResult.lean) realizes every point, including the endpoints. It [raises the desired conditional power sum](Run18TailSpectrumClamp.lean) to $N^{-\beta}$ whenever necessary. This works even if the growth rate oscillates. Passing to a subsequence can change $A$. The interval [reduces to a singleton exactly when $A=1$](Run18TailSpectrumGrowth.lean). Uniform convergence over all feasible laws requires $N^{-\beta}\to1$. The interval describes feasibility. Transferring the Gaussian objective remains open in this part of the formalization.

[18 declarations](TailSpectrum18.tsv) · [audit](TailSpectrum18Audit.lean). Run `lake build TailSpectrum18` and `lake env lean TailSpectrum18Audit.lean`.

## Exactly when the mass is preserved uniformly

Let $N\ge1$ count the labels remaining after a largest atom is deleted, and let $x$ be their combined mass. In the critical window $\beta\to0^+$ and $M\to m>0$, [three statements are equivalent](Run18TailCriterionTest.lean).

* $x/\rho\to m$ uniformly over every feasible law on $N+1$ labels and every choice of largest atom.
* The same convergence holds just for the law with uniform conditional tail.
* $\beta\log N\to0$.

For that test law, [finite exponential rates](Run18TailCriterionExponent.lean) $\beta\log N\to z\ge0$ give exactly the limit $m(1-e^{-\zeta})/(1-e^{-z}e^{-\zeta})$. It is [strictly below $m$](Run18TailCriterionResult.lean) for $z>0$. At infinite rate the limit is $m(1-e^{-\zeta})$. This concerns feasibility and makes no assumption on optimality.

[15 declarations](TailCriterion18.tsv) · [audit](TailCriterion18Audit.lean). Run `lake build TailCriterion18` and `lake env lean TailCriterion18Audit.lean`.

## A conditional entropy criterion with unrestricted dimension

Take the critical scaling $\beta\to0^+$ and $M\to m>0$. Let $x$ be the total mass below a designated largest atom and $q$ the normalized remaining probabilities. Allow the number of labels to vary arbitrarily. For every finite $z\ge0$, [the following limits are equivalent](Run18TailMomentMarked.lean).

$$\beta H_{1+\beta}(q)\to z \quad\Longleftrightarrow\quad
\frac{x}{\rho}\to\frac{m(1-e^{-\zeta})}{1-e^{-z}e^{-\zeta}}.$$

In particular $x/\rho\to m$ exactly when the scaled conditional entropy tends to zero. The [power sum version](Run18TailMomentEquivalence.lean) includes the limit zero of the conditional power sum, corresponding to the mass $m(1-e^{-\zeta})$. The proof uses [two scalar bounds](Run18TailMomentBounds.lean) and [recovers the moment](Run18TailMomentRecover.lean) from the limiting mass. These statements concern all feasible distributions in the critical window.

[22 declarations](TailMoment18.tsv) · [audit](TailMoment18Audit.lean). Run `lake build TailMoment18` and `lake env lean TailMoment18Audit.lean`.

## Exact recovery of the critical tail simplex

Fix $\alpha>1$ and $0<h<\log 2$. For each conditional probability vector $q$, there is a [unique mass](Run18RecoverTailUnique.lean) $x\in(0,1/2)$ such that $(1-x,xq)$ has Rényi entropy $h$. [This parameterization is bijective](Run18RecoverTailChart.lean) onto the entropy slice with the first coordinate largest. Zero entries of $q$ are allowed.

For $\beta\to0^+$ and $M\to m>0$ in fixed tail dimension $d$, the [attainable limits](Run18RecoverTailResult.lean) after deleting the first (largest) coordinate and dividing by $\rho$ are exactly all nonnegative vectors of sum $m$. The [construction](Run18RecoverTailLift.lean) takes $q=y/m$ and meets the entropy constraint exactly for every sufficiently late parameter. This settles recovery of feasible points in Theorem 29. It leaves the objective estimates and the behavior of optimizers at finite order open.

[25 declarations](RecoverTail18.tsv) · [audit](RecoverTail18Audit.lean). Run `lake build RecoverTail18` and `lake env lean RecoverTail18Audit.lean`.

## Uniform tail mass, including growing alphabets

Let $s=1-p_j$ after deleting a largest atom of a law on $n$ labels, and let $h$ be its Rényi entropy of order $1+\beta>1$. Write $\delta=1-e^{-\beta h}$. A [tangent bound at $\rho/n$](Run18TailMassRadius.lean) and [comparison with $h$](Run18TailMassNormalize.lean) give, for positive radius and denominators,

$$\frac{\delta/\rho-\beta(\rho/n)^\beta}{1+\beta-(\rho/n)^\beta}\le\frac{s}{\rho}\le\frac{\delta/\rho}{1-h^\beta}.$$

For the critical radius of Theorem 29, $\beta\to0^+$ and $M\to m>0$ imply [uniform convergence](Run18TailMassUniform.lean) of $s/\rho$ to $m$ over all feasible laws whenever $\beta\log n\to0$. The alphabet may grow and zero probabilities are allowed. In fixed dimension the [scaled tails have converging subsequences](Run18TailMassResult.lean) and every limit is nonnegative with sum $m$. These conclusions concern feasibility. The limiting objective comparison for optimizing Gaussian laws requires additional estimates.

[30 declarations](TailMass18.tsv) · [audit](TailMass18Audit.lean). Run `lake build TailMass18` and `lake env lean TailMass18Audit.lean`.

## Entropy scaling in the critical window

Use the [center and radius](Run18CenterLawBase.lean) of Theorem 29, with $\rho=e^{-k_0}$, $D=1+\beta-\rho^\beta$ and $M=(1-e^{-\beta h})/(D\rho)$. Along any filter with $\beta\to0^+$, for $m>0$ the following [two conditions are equivalent](Run18CenterLawConverse.lean).

* $M\to m$.
* $\beta h/\rho\to m(1-e^{-\zeta})$.

[Logarithmic centering](Run18CenterLawLog.lean) gives $\log(1/h)-k_0-\log\beta\to-\log(m(1-e^{-\zeta}))$. In particular [entropy tends to zero from above](Run18CenterLawEntropy.lean) and $h^\beta\to e^{-\zeta}$. No separate positivity or vanishing hypothesis on the entropy is used. The [explicit inverse](Run18CenterLawInvert.lean) realizes any mass path converging to a positive finite value, with a unique entropy parameter eventually. This part concerns the normalization alone.

[29 declarations](CenterLaw18.tsv) · [audit](CenterLaw18Audit.lean). Run `lake build CenterLaw18` and `lake env lean CenterLaw18Audit.lean`.

## All maximizers in the critical limiting problem

Let $d=c+1\ge2$ be the tail dimension and $m>0$ the total mass. [Exact membership](Run18LimitPeakResult.lean) is determined by the unique transition $\theta(c)$. The constant vector wins exactly when $m\le\theta(c)$. For $m\ge\theta(c)$ include all permutations of $(t,1/t,\ldots,1/t)$ with $t=(m+\sqrt{m^2-4c})/2$.

[The labeled count](Run18LimitPeakCount.lean) is 1 below the transition and $d$ above. At equality it is $d+1$ if $d>2$ and 1 if $d=2$, since [the profiles then coincide](Run18LimitPeakSize.lean). The maximum value is evaluated on a winning profile. These conclusions concern the limiting simplex of Theorem 29. The Gaussian convergence and finite-order transition claims require further proofs.

[24 declarations](LimitPeak18.tsv) · [audit](LimitPeak18Audit.lean). Run `lake build LimitPeak18` and `lake env lean LimitPeak18Audit.lean`.

## A unique critical mass for the limiting maximum

For real $c\ge1$, write $M=t+c/t$, $A=M/(c+1)$ and $D=f(t)+cf(1/t)-(c+1)f(A)$, with $f(y)=y((\log y-1)^2+1)$ for $y>0$. The [derivative](Run18SplitGainDerivative.lean) is $(1-c/t^2)(\log^2 t-\log^2 A)$. The second factor is positive for $t>1$. Thus $D$ [decreases up to $\sqrt c$ and increases thereafter](Run18SplitGainTurn.lean) on $t\ge1$.

For $m\ge 2\sqrt c$ take $t=(m+\sqrt{m^2-4c})/2$. [There is exactly one zero](Run18SplitGainResult.lean) at $m=\theta(c)$, with the sign of $D$ equal to the sign of $m-\theta(c)$. [The location](Run18SplitGainSign.lean) satisfies $\theta(1)=2$ and $2\sqrt c<\theta(c)<c+1$ for $c>1$. The comparison concerns the limiting objective of Theorem 29.

[28 declarations](SplitGain18.tsv) · [audit](SplitGain18Audit.lean). Run `lake build SplitGain18` and `lake env lean SplitGain18Audit.lean`.

## All minimizers in the critical limiting problem

On the nonnegative simplex of mass $m>0$ in dimension $d\ge1$, let $r$ be the first winning support size given by [the adjacent comparison](Run18RungResult.lean). [The complete minimizing set](Run18FillResult.lean) consists of the vectors with $r$ entries equal to $m/r$ and the rest zero. Include also the analogous vectors of support size $r+1$ exactly when $r<d$ and $m=e\sqrt{r(r+1)}$.

[The labeled count and minimum](Run18FillCount.lean) are $\binom dr$ plus $\binom d{r+1}$ in the tie case, and $m((\log(m/r)-1)^2+1)$, respectively. These formulas concern the limiting objective in Theorem 29. The Gaussian convergence step is separate.

[24 declarations](Fill18.tsv) · [audit](Fill18Audit.lean). Run `lake build Fill18` and `lake env lean Fill18Audit.lean`.

## Pairwise transfers on the limiting simplex

For $f(y)=y((\log y-1)^2+1)$ with $f(0)=0$, minimize or maximize $\sum_i f(y_i)$ subject to $y_i\ge0$ and $\sum_i y_i=m$. The [two-entry derivative](Run18ShiftPairDerivative.lean) has sign determined by the product of the varied entries when they are ordered.

* [Every minimum](Run18ShiftPairFace.lean) is constant on its positive support. For unequal positive entries, merging them or averaging them strictly reduces the objective.
* [Every nonconstant maximum](Run18ShiftPairLargest.lean) has one entry $t>1$ and all remaining entries equal to $1/t$. Transfers starting at zero are covered by [continuity at the origin](Run18ShiftPairContinuity.lean).

This classifies necessary shapes in the limiting objective of Theorem 29. The choice between feasible shapes and the transfer from Gaussian width are separate questions.

[22 declarations](ShiftPair18.tsv) · [audit](ShiftPair18Audit.lean). Run `lake build ShiftPair18` and `lake env lean ShiftPair18Audit.lean`.

## Limiting lower comparison in Theorem 29

After deletion of the largest mass, let $d$ be the number of available labels and $m>0$ the total limiting mass. Among $1\le r\le d$, minimize $(\log(m/r)-1)^2$. The [smallest winning count](Run18RungFirst.lean) is

$$r_0=\min\left(d,\left\lceil\frac{\sqrt{1+4(m/e)^2}-1}{2}\right\rceil\right).$$

[Exactly one more count](Run18RungResult.lean) wins if and only if $r_0<d$ and $m=e\sqrt{r_0(r_0+1)}$. That count is $r_0+1$. Every such tie occurs, triple ties are excluded, and all winning counts are ordered as $m$ increases. This is the discrete limiting comparison. The transfer from the finite-order Gaussian problem is a separate step.

[21 declarations](Rung18.tsv) · [audit](Rung18Audit.lean). Run `lake build Rung18` and `lake env lean Rung18Audit.lean`.

## Proposition 28 and the two sides of the transition

[Selection.proposition28](Run18HorizonResult.lean) combines the finite sufficient test below and the subcritical limit. In fixed dimension $n\ge3$, suppose $\beta\to0^+$, $h>0$ eventually and $\beta\log(1/h)\to z>0$. Let $\zeta$ be the [unique positive root](Run18HorizonRoot.lean) of $e^\zeta=1+2\zeta$. The proof allows general filters, in particular sequences.

* For $z<\zeta$, [eventually](Run18HorizonLimit.lean) every maximum has multiplicities $(1,1,n-2)$, and the minimum is the full-support law $Q$ up to permutation.
* For $z>\zeta$, [eventually](Run18HorizonLarge.lean) the maximum is $Q$, and the minimum is the binary law $P$, each up to permutation. The two least stopping depths for the maximum are one.

Both [scaled log-odds endpoints](Run18HorizonEnds.lean) converge to $z$, and the [relative error](Run18HorizonError.lean) vanishes. The critical case $z=\zeta$ requires finer information. The manuscript as a whole remains partially formalized.

[22 declarations](Horizon18.tsv) · [audit](Horizon18Audit.lean). Run `lake build Horizon18` and `lake env lean Horizon18Audit.lean`.

## Simultaneous classification with a wider finite window

Take $n\ge3$, $\alpha=1+\beta>1$, $0<h<\log 2$ and use $K,U,E$ below. Under $K\ge10$ and $E\le1/10$, the [finite part of Proposition 28](Run18SpreadResult.lean) holds with the relaxed bound $\beta U\le2/3$ in place of $1/2$. Every maximizing law has multiplicities $(1,1,n-2)$. The [entire minimizing set](Run18SpreadMinimum.lean) consists of the $n$ permutations of one full-support law with one large entry and $n-1$ equal smaller ones.

In fact it suffices to have $\beta\le1/37$ and $\alpha(1+2E)G(\beta U)<2(1-E)$. The [necessary price inequality](Run18ExchangeRateResult.lean) bounds the ratio of the two total tail masses by two. This [controls the change in log odds](Run18SpreadRatio.lean) and [rules out all shorter supports](Run18SpreadExclude.lean) after the two-level reduction. The [rational estimates](Run18SpreadConstant.lean) include $G(2/3)<10/7$. No numerical search for a transition is used.

[19 declarations](Spread18.tsv) · [audit](Spread18Audit.lean). Run `lake build Spread18` and `lake env lean Spread18Audit.lean`.

## Three maximizing levels from a relative error bound

For $n\ge3$, $\alpha>1$ and $0<h<\log 2$, let $K,U$ be the two log-odds bounds below and set

$$E=n\log(\sqrt{2\pi}(1+2\sqrt K))/K.$$

For $K\ge10$, [the squared price gap](Run18RegimeGap.lean) between the two largest masses is at least $4(1-E)$ times their log ratio. The loss estimate uses the actual log ratio and is [uniform above the lower endpoint](Run18RegimeScale.lean). Consequently, when $G((\alpha-1)U)<2(1-E)$ with $G(t)=(e^t-1)/t$, [every maximizing law](Run18RegimeMax.lean) has three distinct positive masses with multiplicities $(1,1,n-2)$. This identifies the multiplicities without asserting uniqueness of the maximizing orbit.

[12 declarations](Regime18.tsv) · [audit](Regime18Audit.lean). Run `lake build Regime18` and `lake env lean Regime18Audit.lean`.

## The cost of increasing support at fixed entropy

Take $\alpha>1$. Consider two laws of equal Rényi entropy, each with one larger mass and respectively $m$ and $l>m\ge1$ equal smaller masses. Write $r,u$ for their total tail masses and $w$ for the log ratio of the head to a single tail mass in the second law. Put $C=\alpha(\exp((\alpha-1)w)-1)/(\alpha-1)$. A [finite entropy comparison](Run18ExchangeRateLaw.lean) gives

$$r>u,\qquad r\log(l/m)\le C(r-u).$$

Under the ordered-pair hypotheses, if the first law minimizes Gaussian width, its [pricing solution must satisfy](Run18ExchangeRateResult.lean)

$$x^2+2\log(l/m)\le 2C,$$

where $x$ is the positive price gap. This obstruction combines the entropy comparison with the trial price on the larger support.

[13 declarations](ExchangeRate18.tsv) · [audit](ExchangeRate18Audit.lean). Run `lake build ExchangeRate18` and `lake env lean ExchangeRate18Audit.lean`.

## A width comparison across supports

Suppose a pricing solution for $p$ has one price at zero and $m\ge1$ other active prices equal to $-x$, where $x>0$. Let the mass at the first price be $p_i$. Choose any positive coordinate $q_j$ of another law with $1+l$ active labels, $l>m$. Then [the width strictly decreases](Run18OfferWidth.lean) under the condition

$$\left(1+\frac{2\log(l/m)}{x^2}\right)(1-q_j)<1-p_i.$$

The remaining positive entries of $q$ can be unequal. The [difference of face costs](Run18OfferDiff.lean) follows by integrating a difference of distribution functions. Trial prices and the discrete integral comparison then give an [exclusion test at fixed entropy](Run18OfferExclude.lean). This is a further step towards Proposition 28.

[12 declarations](Offer18.tsv) · [audit](Offer18Audit.lean). Run `lake build Offer18` and `lake env lean Offer18Audit.lean`.

## A finite comparison of Gaussian integrals

Let $\Phi$ be the standard normal CDF and set

$$V_m(x)=\int_{\mathbb R}\Phi(t)(1-\Phi(t+x)^m)\,dt.$$

For every pair of integers $1\le m<l$ and $x>0$, [the discrete comparison](Run18DilationResult.lean) is

$$y\ge x+\frac{2\log(l/m)}{x}\quad\Longrightarrow\quad V_l(y)\le V_m(x).$$

[Concavity of the logarithm](Run18DilationBase.lean) and a [supporting line](Run18DilationLine.lean) bound the change by a difference of weighted binary tails. Translating the argument by $d=\log(l/m)/x$ [gains the factor](Run18DilationShift.lean) $\exp(-xd)=m/l$ while reducing the weight. [Gaussian domination](Run18DilationDecay.lean) supplies integrability on the entire line. No differentiation in the number of labels is needed. This is one step towards Proposition 28.

[20 declarations](Dilation18.tsv) · [audit](Dilation18Audit.lean). Run `lake build Dilation18` and `lake env lean Dilation18Audit.lean`.

## Theorem 27 and exact labeled counts

[Selection.theorem27](Run18LowEndsResult.lean) combines both sufficient tests for $n\ge3$, $\alpha>1$, $0<h<\log2$. With $K,U,\beta,G$ as below, the first test is

$$G(\beta K)>2+\frac{2(2+\sqrt{2\log(n-1)})}{\sqrt K}.$$

Then the [maximizers](Run18LowEndsMaximum.lean) are exactly the $n$ permutations of the full-support law with a single largest mass and equal smaller masses. Both least stopping depths are 1. The [minimizers](Run18LowEndsMinimum.lean) are exactly the $n(n-1)$ assignments of the two distinct positive masses to an ordered pair of different labels. Thus both orbits are unique.

The second test is
$$G(\beta U)<2-\frac{2\log((n-1)\sqrt{2\pi}(1+\sqrt{2U}))}{K}.$$
Every maximizer then has [three levels](Run18LowEndsMax.lean) of multiplicities $(1,1,n-2)$. This does not assert uniqueness of the maximizing orbit. Neither strict test alone decides its boundary.

[17 declarations](LowEnds18.tsv) · [audit](LowEnds18Audit.lean). Run `lake build LowEnds18` and `lake env lean LowEnds18Audit.lean`. The manuscript as a whole and the clean replay remain incomplete.

## From entropy to a strict splitting sign

For $n\ge3$, $\alpha>1$ and $0<h<\log 2$, the [leading pair](Run18BandTestChoose.lean) exists on every feasible support face. Its log odds belong to $[K,U]$, with $\beta=\alpha-1$,

$$K=-\log(e^h-1),\qquad U=\log\frac{n-1}{1-\exp(-\beta h/\alpha)}.$$

Using $G(z)=(e^z-1)/z$, the [two tests](Run18BandTestTests.lean) compare $G(\beta K)$ to the upper score bound and $G(\beta U)$ to the lower one. The [conversion identity](Run18BandTestRatio.lean) turns these into strict splitting inequalities. Under the first test every stationary distribution has exactly two positive levels and a minimizing distribution has just one runner-up. Under the second a maximizing distribution has a unique runner-up. The [joint statement](Run18BandTestJoint.lean) keeps the same pair throughout. It uses the previously verified contact certificate; it is not a computer-free proof.

[16 declarations](BandTest18.tsv) · [audit](BandTest18Audit.lean). Run `lake build BandTest18` and `lake env lean BandTest18Audit.lean`.

## A two-sided score estimate on any support face

For $n\ge3$, let $i$ be the unique leading label and $j$ any runner-up of positive mass. Put $k=\log(p_i/p_j)$, $x=v_i-v_j$ and $m=M(-v_j)$ for a stationary price solution. For any $0<K\le k\le U$, [the normalized score](Run18LowBandInterval.lean) satisfies

$$2-\frac{2\log((n-1)\sqrt{2\pi}(1+\sqrt{2U}))}{K}
\le \frac{xm}{k}\le
2+\frac{2(2+\sqrt{2\log(n-1)})}{\sqrt K}.$$

The [binary win probability](Run18LowBandPair.lean) is bounded by the total mass outside the leader. An [affine lower bound](Run18LowBandLine.lean) for an exponential is nonpositive on negative observations. Integrating this bound against the winning density and using the [shifted binary integral](Run18LowBandBudget.lean) gives the [upper score](Run18LowBandScore.lean) directly. This is the analytic estimate in Theorem 27. Applying its sign to the two optimization problems requires further steps.

For related Gaussian choice models see Peter Cotton's [work on multinomial probit calibration](https://github.com/microprediction/winning/blob/02940dad112ce39fbc6ab66d372f82bc035aac9a/papers/factor-probit-transform/scalable-share-calibration.tex). The estimate above concerns a specific logarithmic score for stationary laws.

[24 declarations](LowBand18.tsv) · [audit](LowBand18Audit.lean). Run `lake build LowBand18` and `lake env lean LowBand18Audit.lean`.

## Proposition 34 including the entropy thresholds

[Selection.proposition34](Run18FaceLimitTotal.lean) combines the eventual shapes, the uniqueness of the limiting mass and gap, and the logarithmic rate for every choice of maximizing distributions as $\alpha\downarrow1$. For $2\le k<n$ and $\log(k-1)<h\le\log k$, write $z_\alpha$ for the smallest mass. At $h=\log k$ the gap tends to zero. If $m_k$ is the [uniform Gaussian score](Rank8Mean.lean), then

$$\lim_{\alpha\downarrow1}(\alpha-1)^2\log z_\alpha=-\frac{k}{2(k+1)m_k^2}.$$

The proof uses [pointwise convergence](Run18FaceLimitValue.lean) of the log integrals and [concavity](Run18FaceLimitShape.lean). A [lower](Run18FaceLimitLower.lean) and an [upper](Run18FaceLimitUpper.lean) secant comparison at fixed exterior points determine the [moving slope](Run18FaceLimitSlope.lean) even when both arguments coalesce. No derivative limit under the integral is assumed. The result is pointwise in dimension and entropy. It makes no assertion of a unique maximizing orbit in the three-level case.

[14 declarations](FaceLimit18.tsv) · [audit](FaceLimit18Audit.lean). Run `lake build FaceLimit18` and `lake env lean FaceLimit18Audit.lean`. Earlier entries record intermediate results. The full manuscript and the clean replay remain in progress.

## The vanishing probability in open entropy bands

Fix $2\le k<n$ and $\log(k-1)<h<\log k$. Let the Shannon boundary masses be $a=(1-u)/(k-1)$ and $0<u<1/k$. Let $D$ be the unique positive number with
$$\int_{\mathbb R}\varphi(t)\,\Phi(t-D)^{k-1}\,dt=u.$$
For every choice of maximizing laws, if $z_\alpha$ is the smallest mass, [the logarithmic decay rate](Run18ThresholdInterior.lean) is
$$\lim_{\alpha\downarrow 1}(\alpha-1)^2\log z_\alpha=
-\frac{k}{2(k+1)}\left(\frac{D}{\log(a/u)}\right)^2.$$

[Convergence of both gaps](Run18ThresholdGaps.lean) follows by comparing middle-label winning probabilities at two fixed deficits. [Exponential tangent bounds](Run18ThresholdExp.lean) identify the multiplier through the logarithmic secant slope. [Price variables exist](Run18ThresholdLift.lean) for every such family, without a continuity or measurability hypothesis on the choice of laws. At $h=\log k$ the gaps still converge in the stated sense. The rate there requires evaluating a secant with coalescing endpoints.

[26 declarations](ThresholdMass18.tsv) · [audit](ThresholdMass18Audit.lean). Run `lake build ThresholdMass18` and `lake env lean ThresholdMass18Audit.lean`.

## Tail probabilities at three Gaussian offsets

Set $k=j+1$. A label at offset $-x$ competes with $j$ labels at zero, one at $-d$, and $m-1$ others at $-x$. Write $V$ for its winning probability. [Two-sided estimates](Run18WinningCost.lean) give
$$\frac{k}{2(k+1)}(x-d)^2\le -\log V\le
L\left(\frac{kx}{k+1}\right)+k L\left(\frac{x}{k+1}\right)+(m-1)\log2,$$
where $0\le d\le x$ and $L(y)=-\log\Phi(-y)$. The lower bound on $V$ comes from a [threshold event](Run18WinningLower.lean), and the upper bound uses [Gaussian tilting](Run18WinningUpper.lean). If $x\to\infty$ and $d$ tends to a finite nonnegative limit through nonnegative values, [the information per squared gap](Run18WinningLimit.lean) tends to $k/(2(k+1))$.

[Optimal three-level laws satisfy the price system](Run18WinningSystem.lean). For Proposition 34, [the scale conversion](Run18WinningTransfer.lean) assumes convergence of $d$ and $\beta T\to c>0$, where $T$ is the multiplier. It proves $t_\beta^\beta\to0$, $\beta x\to c$ and $\beta^2\log t_\beta\to-kc^2/(2(k+1))$. The two input limits remain separate.

[31 declarations](WinningRate18.tsv) · [audit](WinningRate18Audit.lean). Run `lake build WinningRate18` and `lake env lean WinningRate18Audit.lean`.

## Mass convergence at order one

[The uniform estimate](Run18ContinuityUniform.lean) is
$0\le H_1(p)-H_\alpha(p)\le n(\alpha-1)$ for any law on $n$ labels and $\alpha>1$. It applies to moving probability vectors, including the boundary of the simplex. For a related Lean proof of the two-sided limit at a **fixed** law, see [JD-Jones-ASES, EntropyOrder](https://github.com/JD-Jones-ASES/renyi-monotonicity/blob/f990878ac03c85b08e80f8b169cbec5941d34e6a/RenyiMonotonicity/EntropyOrder.lean#L149).

[The leading masses in Proposition 34](Run18ContinuityLeading.lean) have a common limit along every choice of maximizers as $\alpha\downarrow1$. If $2\le k<n$ and $\log(k-1)<h\le\log k$, the three strictly decreasing masses have multiplicities $k-1,1,n-k$ for all sufficiently small positive $\alpha-1$. Their limits are $((1-u)/(k-1),u,0)$, where the [Shannon equation](Run18ContinuityRoot.lean) has a unique solution $0<u\le 1/k$. At $h=\log k$ the two leading limits agree. The minimizing law has one large mass and an equal tail. [The last band](Run18ContinuityBands.lean) has exactly $n$ labeled maximizing laws and $n$ labeled minimizing laws.

The limit of $(\alpha-1)^2\log t_\alpha$ for the last mass requires a separate rate estimate. [31 declarations](LeadingMass18.tsv) · [audit](LeadingMass18Audit.lean). Run `lake build LeadingMass18` and `lake env lean LeadingMass18Audit.lean`.

## Corollary 16 and the Shannon asymptotic

[Corollary 16](Run18ShannonTotal.lean) now combines all three parts. For each admissible trace entropy and $D\ge0$, the sharp Gaussian value at every feasible level equals $D/\sqrt 2$ times the independent optimum. For $0<h<H_2$ the same binary formula holds with equality or an entropy budget. At [zero diameter](Run18ShannonZero.lean) the value is zero for every prescribed law.

For $n\ge2$, $D>0$ and Shannon entropy, [the sharp value](Run18ShannonLimit.lean) satisfies

$$\lim_{h\downarrow0}\frac{V_D(h)}{D\sqrt 2\,h/\sqrt{\log(1/h)}}=1.$$

Write $u=\Phi(-x)$ and $B(u)=-u\log u-(1-u)\log(1-u)$. [The elementary entropy remainder](Run18ShannonEntropy.lean) gives $0\le B(u)/u+\log u\le1$. The [tail calculation](Run18ShannonGrowth.lean) gives $B(u)/(ux^2)\to1/2$ and $\log(1/B(u))/x^2\to1/2$. [Monotonicity](Run18ShannonInverse.lean) transfers the limit to $h\downarrow0$. The result uses the Gaussian model defined under Theorem 17, including singular linear images and extra selector randomness. The general noise classification in Theorem 15 remains open in this formalization.

[34 declarations](EntropyLimit18.tsv) · [audit](EntropyLimit18Audit.lean). Run `lake build EntropyLimit18` and `lake env lean EntropyLimit18Audit.lean`.

## Gaussian selection under a trace entropy

For a continuous summand $\psi$ vanishing at both endpoints, assume $\psi''<0$ in the interior and $-x\psi''(x)$ nonincreasing. [The precise assumptions](Run18TraceBase.lean) require two derivatives on the interior only. Put $S(p)=\sum_i\psi(p_i)$ and $H_k=k\psi(1/k)$.

* [Existence and sharp comparison](Run18TraceAll.lean) hold for every $0\le h\le H_n$. The Gaussian optimum is $D/\sqrt2$ times the independent standard normal optimum, with the same set of laws, optimizing jointly over models of increment diameter at most $D>0$ and selectors.
* [The low entropy formula](Run18TraceLow.lean) for $n\ge2$ and $0<h<H_2$ is $D\varphi(\Phi^{-1}(u))$ for either $S=h$ or $S\le h$. The equation $\psi(u)+\psi(1-u)=h$ has a unique solution in $(0,1/2)$. The proof [compares all power sums above order one](Run18TracePower.lean) by adding a positive multiple of $x^a$ to $\psi$ and [splitting at the mass off the largest atom](Run18TraceSplit.lean).
* [Shannon entropy](Run18TraceSharp.lean) has $H_2=\log 2$. This batch gives the exact value. The small-entropy asymptotic requires a further limit argument. The general noise and law classification assertions in Theorem 15 remain separate.

[27 declarations](TraceChoice18.tsv) · [audit](TraceChoice18Audit.lean). Run `lake build TraceChoice18` and `lake env lean TraceChoice18Audit.lean`.

## A sharp upper bound from power sums near order one

Take $n\ge2$ and $0<u<1/2$. Impose on a probability vector $p$ the constraints

$$\sum_i p_i^a\ge u^a+(1-u)^a
\quad\text{for } 1<a\le 1+\frac{1}{400(1+\log n)}.$$

[The largest independent Gaussian width](Run18QuotaValue.lean) under these constraints is $\sqrt2\,\varphi(\Phi^{-1}(u))$. The law with masses $1-u,u$ and all other entries zero attains the bound.

The proof uses only one order for each error tolerance. [The largest atom](Run18QuotaHead.lean) is at least $1-u$. Choose [a small positive order gap](Run18QuotaSmall.lean) and optimize at the binary Rényi level. [The two leading labels](Run18QuotaTwo.lean) carry all but a controlled remainder. [Merging this remainder](Run18QuotaDistance.lean) gives a binary law near the optimizer with smaller mass at most $u$. [Uniform continuity](Run18QuotaValue.lean) finishes the estimate without differentiating an optimal value with respect to the order. Extending the test to trace entropies requires a separate implication from their curvature assumptions.

[24 declarations](BinaryQuota18.tsv) · [audit](BinaryQuota18Audit.lean). Run `lake build BinaryQuota18` and `lake env lean BinaryQuota18Audit.lean`.

## Theorem 17 and sharp Gaussian selection

[Theorem 17](Run18OrdersTotal.lean) combines [the independent case](Run18OrdersStatement.lean) with the selection result below. It covers full support of maximizers, the universal order boundary with strict reversal in dimension three below it, the all-level threshold in each dimension, its limiting constant and the fixed positive entropy expansion. The two endpoint entropies are handled separately. [The selection threshold](Run18OrdersGaussian.lean) is the same. Strictly above it there are exactly $n$ maximizing probability vectors at each interior entropy for $n\ge 3$.

For $D>0$ let the observation vector have the law of $AZ$, where $A$ is any real rectangular matrix and $Z$ has independent standard normal coordinates. This definition of a centered Gaussian vector includes singular laws. The observations and the selector may be defined on a larger probability space. The [moment calculation](Run18BridgeMoment.lean) proves centering, integrability of squared differences and $\mathbb E(G_i-G_j)^2=\|A_i-A_j\|^2$.

For any probability vector $p$, including zero components, [the best possible reward](Run18BridgeSharp.lean) over all such observations with $\mathbb E(G_i-G_j)^2\le D^2$ and all measurable selectors with law $p$ is

$$\max\mathbb E[G_I]=\frac{D}{\sqrt{2}}\,W(p).$$

[The upper bound](Run18BridgeBound.lean) uses the same offsets for the Gaussian comparison and then takes the infimum in the independent model. A scaled independent vector attains the bound. [The set of maximizing laws](Run18BridgeOpt.lean) transfers to any constraint on $p$ for which the independent maximum exists. This is a joint optimization over models and selectors. A fixed observation model may attain less.

For $\alpha>1$ and $0\le h\le\log n$, [the Rényi statement](Run18BridgeRenyi.lean) gives the sharp value and both implications for equality of the optimizing laws. [The finite list](Run18BridgeRoster.lean) transfers the exact count and the least initial and permanent stopping depths to these probability vectors. The list uses exact real comparisons.

For the fixed-mass problem see also [Yongxian Zhang, Theorem 3](https://github.com/mxym/math/blob/f4c80083b8d2bb31f4c211247f1ac3d06ce2c492/research/gaussian-prescribed-mass-centroid-ellipsoid/paper.md#L237) on a covariance bound with a mass-dependent metric and the accompanying [scope of the Lean proofs](https://github.com/mxym/math/blob/f4c80083b8d2bb31f4c211247f1ac3d06ce2c492/research/gaussian-prescribed-mass-centroid-ellipsoid/formal/README.md). The argument here uses a direct comparison of shifted maxima. We make no priority claim for the fixed-mass inequality.

[38 declarations](GaussianChoice18.tsv) · [audit](GaussianChoice18Audit.lean). Run `lake build GaussianChoice18` and `lake env lean GaussianChoice18Audit.lean`.

## Expected Gaussian maxima with common offsets

[Finite Sudakov–Fernique comparison](Run18TurnMax.lean) allows rectangular matrices $A,B$ with the same positive number $n$ of rows and possibly different numbers of columns. If $\|A_i-A_j\|^2\le\|B_i-B_j\|^2$ for all pairs, then for every $d\in\mathbb R^n$ and standard Gaussian inputs of the appropriate sizes,

$$\mathbb E\max_i((AZ)_i+d_i)\le \mathbb E\max_i((BZ')_i+d_i).$$

The [derivative under the integral](Run18TurnUnder.lean) has a common integrable bound along $\cos(t)AZ+\sin(t)BZ'+d$ with independent inputs. [Integration by parts in each block](Run18TurnFirst.lean) gives [the sign of the mean derivative](Run18TurnSign.lean). Applying the [smooth comparison](Run18TurnSmooth.lean) at scale $k>0$ and [bounding the error](Run18TurnSandwich.lean) by $\log(n)/k$ rules out every strictly positive gap in the wrong direction. The proof includes singular covariance and zero latent dimension.

This classical comparison has other Lean treatments. See [the centered covariance form](https://github.com/RemyDegenne/Maiti2026Power/blob/e1d921f9ac6d3fc66bdbdfc93fd2d5fab2825faa/Maiti2026Power/ForLMLExplore/Probability/SudakovFernique.lean#L274), [a comparison for shift-invariant submodular tests](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/lean/OAI/NumberTheory/Langlands/GaussianRows/Compare.lean#L251) and [a log-partition comparison](https://github.com/pmaronow/slowequilibration-palomar/blob/a28aaa336343c4caf43791ababd8ed0ee5c7b58e/SlowEquilibration/GaussianIncrementComparison.lean#L55). Here the offset vector is explicit and the proof uses the product-coordinate identities in this repository.

[27 declarations](GaussianMax18.tsv) · [audit](GaussianMax18Audit.lean). Run `lake build GaussianMax18` and `lake env lean GaussianMax18Audit.lean`.

## Gaussian integration by parts for finite log weights

On a product of standard normals, [the coordinate identity](Run18SteinIdentity.lean) gives $\mathbb E[Z_j f(Z)]=\mathbb E[g(Z)]$ for continuous bounded $f,g$ when the derivative in coordinate $j$ is $g$. Bounds on other partial derivatives are unnecessary. The [one-dimensional calculation](Run18SteinLine.lean) also allows polynomial growth of both functions.

Let $A$ have rows $A_i$, put $X=cAZ+d$ and let $p_i(X)=\exp(X_i)/\sum_j\exp(X_j)$. Combining [the integral identity](Run18GibbsMaster.lean) with [the pair formula](Run18GibbsEnergy.lean) gives

$$\mathbb E\sum_i p_i(X)(AZ)_i
=\frac c2\,\mathbb E\sum_{i,j}p_i(X)p_j(X)\|A_i-A_j\|^2.$$

The pair sum for fixed weights increases with the squared distances. This step belongs to the proof of the correlated comparison. It does not yet compare the expectations at the endpoints of an interpolation.

Related Lean work includes [a coordinate Stein identity](https://github.com/fxeqxmulfx/transformer/blob/4f85620da7c268eb7067aeb46bee4c6159e6eb66/src/Transformer/Homogenized/Section7_StandardGaussianPolynomialStein.lean#L93) for continuously differentiable tests with polynomial bounds, and [Gaussian interpolation](https://github.com/fxeqxmulfx/transformer/blob/4f85620da7c268eb7067aeb46bee4c6159e6eb66/src/Transformer/Homogenized/GaussianInterp.lean#L101) for tests with bounded derivatives of orders zero through two. This development uses its own scalar proof and product coordinates. The integration by parts principle is classical.

[39 declarations](GaussianStein18.tsv) · [audit](GaussianStein18Audit.lean). Run `lake build GaussianStein18` and `lake env lean GaussianStein18Audit.lean`.

## Exact leading constant for the critical order of maxima

For $n\ge3$ let $\tau_n$ be the least order above one for which the single large mass with a uniform tail maximizes the Gaussian selection value at every entropy level. Write $K_n=\sqrt{2\log n}$. [The limit theorem](Run18CrownLimit.lean) proves

$$\lim_{n\to\infty} K_n(\tau_n-1)=\lambda_*=\frac{1}{\sqrt\pi\log 2}.$$

The binary entropy test gives the [lower bound](Run18ScanBelow.lean). For each fixed $L>\lambda_*$, take $k=K_{n-1}$ and $a=1+L/k$. With $D=L/2$, the [separation condition](Run18CrownSpace.lean) holds eventually. The [tail estimate](Run18CrownTail.lean) is exponentially small in $k$. These estimates [activate](Run18CrownActivate.lean) the [finite sufficient test](Run18BulkFinite.lean) with truncation $t=\sqrt{2\log k}$. Thus $\tau_n\le 1+L/k$ eventually, and passing to $K_n$ gives the same upper constant.

For any $L_-<\lambda_*<L_+$ the [two tests](Run18CrownPhase.lean) hold simultaneously for all large $n$ and all orders $a>1$.

* If $K_n(a-1)\le L_-$, the set of single-leader parameters with a strict loss has positive length.
* If $K_n(a-1)\ge L_+$, every interior entropy level has precisely $n$ labeled maximizers. Both least stopping layers equal one.

This completes the limit in Theorem 17 for independent Gaussian selection. The comparison across correlated Gaussian vectors is a separate assertion.

[15 declarations](MaximumLimit18.tsv) · [audit](MaximumLimit18Audit.lean). Run `lake build MaximumLimit18` and `lake env lean MaximumLimit18Audit.lean`.

## An explicit mass floor and a finite test for the maximum

Write $K_n=\sqrt{2\log n}$, $\beta=a-1>0$. Suppose $n\ge3$ and choose

$$0<D\le\beta(K_n-1-3/\sqrt{\beta}),\qquad R=2+\frac9{2D^2}+\log(1+1/D),\qquad \delta=e^{-R}.$$

Consider an interior entropy level. If a maximizing law is outside the one-large shape, [at least two labels exceed the least mass](Run18BulkUpper.lean), and **every** label above the minimum carries more than $\delta$. The proof bounds the [score at the bottom](Run18BulkFloor.lean) below by $K_n-1$, the [leading secant](Run18BulkRate.lean) above by $1/D$, and the [log mass difference](Run18BulkSecant.lean) above by $4/D^2$. [Repeated top labels](Run18BulkShape.lean) are included.

For $a\le2$, set $T=n^{-\beta}/\delta$ in the [group comparison](Run18GroupScreen.lean). [Splitting off the minimum labels](Run18BulkExtract.lean) justifies this bound even when their total mass tends to zero. Use $C=1/\sqrt{2\pi}$, $U(t)=\mathbb E[(Z-t)_+]$ for a standard normal, $S=\beta/(a(1+\beta R))$, $k=K_{n-1}$, $V=\sqrt{k^2-2\log k}-t$, $A=SV-\lambda_*$. If $t,V,A\ge0$ and

$$TV+4C/k+1/(Ck)+U(t)<A\delta,$$

[the scalar test](Run18BulkFinite.lean) implies $\tau_n\le a$ and the one-large shape for every maximizer at every interior level. This is a sufficient condition.

[20 declarations](MaximumMass18.tsv) · [audit](MaximumMass18Audit.lean). Run `lake build MaximumMass18` and `lake env lean MaximumMass18Audit.lean`.

## A uniform comparison for two groups of labels

Consider a law $bp+(1-b)q$ on $n\ge3$ labels with disjoint supports, $0<b<1$. For any truncation level $v$, [the group bound](Run18GroupCost.lean) gives

$$W(bp+(1-b)q)\le bW(p)+(1-b)v+G(b)+nU(v),$$

where $G$ is the binary Gaussian profile and $U(v)=\mathbb E[(Z-v)_+]$ for a standard normal $Z$. Write $k=\sqrt{2\log(n-1)}$, $C=1/\sqrt{2\pi}$ and $V=\sqrt{k^2-2\log k}-t\ge0$ for $t\ge0$. Suppose $-\log p_i\le R$ on the support of $p$, $a>1$, $R\ge0$. Put $S=(a-1)/(a(1+(a-1)R))$ and $T=(1-b)^a\sum_i q_i^a/(ab^{a-1})$. At an interior entropy level a maximizing mixture [must satisfy](Run18GroupScreen.lean)

$$(SV-\lambda_*)bH_1(p)\le TV+4C/k+1/(Ck)+U(t).$$

If $k\to\infty$, $a\to1$, $(a-1)k\to L>\lambda_*$, $(a-1)R\to0$ and $kT\to0$, then [uniformly in the entropy level](Run18GroupUniform.lean), $bH_1(p)\to0$. This [rules out](Run18GroupPair.lean) two distinct labels in that block both carrying mass bounded away from zero. The scale conditions on the block and the tail are hypotheses of this result.

[30 declarations](GroupTest18.tsv) · [audit](GroupTest18Audit.lean). Run `lake build GroupTest18` and `lake env lean GroupTest18Audit.lean`.

## Computing and bounding the critical order for maxima

Write $q(z)=(z,(1-z)/(n-1),\ldots)$ with $1/n<z<1$. For order $a$ let $F_n(a)$ consist of the $z$ for which $W(q(z))$ is strictly less than the [upper profile](Orbit11Quadrature.lean) at its own entropy. The [strict gap set](Run18ScanDefect.lean) is open. [The threshold formula](Run18ScanTau.lean) gives, for $n\ge2$,

$$\tau_n=1+\int_1^2{\bf1}\{|F_n(a)|>0\}\,da.$$

Here $|F_n(a)|$ is length. This test only uses strict failure and permits ties at the critical order.

For $n\ge3$ put $K_n=\sqrt{2\log n}$, $b_n=\tau_n-1$, $\lambda_*=1/(\sqrt\pi\log 2)$ and $Z_n=\sqrt{2\log K_n}$. [The lower comparison](Run18ScanPoint.lean) gives, for every $\epsilon>0$ and all sufficiently large $n$,

$$1/b_n < (K_n+Z_n)/\lambda_*-1-(\log 2)/2+\epsilon.$$

On the other side the [explicit bound](Run18ScanAbove.lean) holds for $n\ge4$. It yields $K_nb_n<\sqrt\pi/2+C b_n$ eventually for every $C>2/\sqrt\pi$. In particular, for every $L<\lambda_*$ and $U>\sqrt\pi/2$, the [two-sided comparison](Run18ScanBand.lean) gives $L<K_nb_n<U$ eventually. The lower and upper constants still differ.

[26 declarations](MaximumScale18.tsv) · [audit](MaximumScale18Audit.lean). Run `lake build MaximumScale18` and `lake env lean MaximumScale18Audit.lean`.

## The all-entropy threshold for maxima

For $n\ge3$ let $Q$ have one large coordinate and $n-1$ equal smaller coordinates. [The phase theorem](Run18RayLimit.lean) gives an order $\tau_n>1$ such that $Q$ is optimal at every interior entropy level exactly for $\alpha\ge\tau_n$. This includes the critical order. [Above it](Run18RayExact.lean), every maximizer belongs to that orbit, the labeled count is exactly $n$, and both least stopping layers are 1. At entropy 0 and $\log n$, the constraints alone determine the sorted law.

[Monotonicity](Run18RayMove.lean) follows by holding width fixed, increasing the order and applying the exchange theorem to the leading mass. [Closedness](Run18RayOrder.lean) follows by comparing power sums of fixed laws. A [strict lower bound](Run18RayLower.lean) comes from any full one-leader test law with masses $x>y>0$ and offset gap $g$. Set $L=\log(x/y)$ and $D=gJ'(v)/y$, with $v$ the offset at the smaller mass. Strict log concavity gives $D>L$. A [necessary condition](Run18RaySlope.lean) for local optimality gives $\alpha-1\ge(D-L)/(DL)$. The same prices work at every order after changing the two affine coefficients.

[Dimension bounds](Run18RayBounds.lean) give $\tau_3=2-4/(3\sqrt3)$ and $\tau_n\le1.23$ for $n\ge4$. The estimate $\tau_n\le1+\sqrt{0.92/\log n}$ implies convergence to one. The precise scaled limit in Theorem 17 and the classification of critical ties remain open in this formalization.

[33 declarations](MaximumRay18.tsv) · [audit](MaximumRay18Audit.lean). Run `lake build MaximumRay18` and `lake env lean MaximumRay18Audit.lean`.

## Integral formula for the common reversal threshold

For a continuous cut $f$ on $[0,W]$ let $A_f(t)$ be the area of pairs $0\le x<y\le W$ with $f(y)<t$ and $f(y)\le f(x)$. [Positivity](Run18ValleyExact.lean) is equivalent to existence of a single such pair. In the equality case, either the curve is constant between the points, or a strict inversion ends below $t$. [Measurability](Run18ValleyIntegral.lean) only uses continuity on the stated interval.

For dimension $n+1$ use the $n-1$ actual cuts, their terminal height $e_n$ for the last cut, and the peak $P_n$ of that last cut. Compute

$$L_n=1+\int_1^2 {\bf1}\{A_f(t)=0\text{ for all cuts }f\}\,dt.$$

This is the [infimum of the inversion heights](Run18ValleyLevel.lean), with 2 included. Take $G_n=L_n$ if $L_n<e_n$. Otherwise take $G_n=2$ if the weak band test at $e_n$ detects a reversal, and $G_n=e_n$ if it does not. The [contact check](Run18ValleyGate.lean) matters when an infimum is unattained. Set $H_n=P_n$ if $n=2$, $P_n<e_{n-1}$ or $e_n<P_n=e_{n-1}$, and $H_n=2$ otherwise.

[The formula](Run18ValleyUniform.lean) gives the sharp common threshold as $\inf_{n\ge2}(\min(G_n,H_n)-1)$. Truncating to $2\le n\le N$ gives the corresponding exact test for dimensions 3 through $N+1$. Each term uses bounded depth integrals and real comparisons. The infinite infimum has not been evaluated here.

[27 declarations](InversionArea18.tsv) · [audit](InversionArea18Audit.lean). Run `lake build InversionArea18` and `lake env lean InversionArea18Audit.lean`.

## Testing the common interval by support cuts

In dimension $n+1$ write $C_k$ for the actual cut at size $k$, $w_k$ for the uniform width, $e_n=C_n(w_n)$ and $P_n=1+p_n=\max C_n$. The [terminal sign identities](Run18AnchorRule.lean) hold for every $n\ge2$, including the first extension from two to three labels. Under both single-level rules in dimensions 3 through $n+1$, every forced reversal in the last dimension admits a [uniform endpoint witness](Run18AnchorCriterion.lean).

For $t\ge0$ set $c=1+t$. The [common-interval criterion](Run18AnchorGlobal.lean) states that the two rules hold for all dimensions at every $0<\beta<t$ iff each $n\ge2$ passes three tests.

1. Whenever $0\le u<v\le w_k$ and $C_k(v)<\min(c,e_n)$, one has $C_k(u)<C_k(v)$ for $2\le k\le n$.
2. If $e_n<c$, some such $k,u,v$ satisfy $C_k(u)\ge e_n=C_k(v)$, with only the index and width restrictions imposed.
3. Require $c\le P_n$ when $n=2$, $P_n<e_{n-1}$, or $e_n<P_n=e_{n-1}$.

The distinction between equal heights in the [third test](Run18AnchorBlock.lean) is essential. When $e_n<P_n$ and either $n=2$ or $P_n\le e_{n-1}$, [a rule fails](Run18AnchorPeak.lean) at $\beta=p_n$ in a dimension between 3 and $n+1$. Identifying the manuscript constant $B_7^+$ still requires estimates of the actual cuts.

[29 declarations](AnchorTests18.tsv) · [audit](AnchorTests18Audit.lean). Run `lake build AnchorTests18` and `lake env lean AnchorTests18Audit.lean`.

## Inverting the least stabilizing dimension

For each $j\ge2$ let $p_j$ be the maximum of the **actual last support cut** in dimension $j+1$, expressed as an increment over order one. Put $T_d=\sup_{j\ge d}p_j$ for $d\ge2$. All competing sizes in the old dimension are included. Pairwise comparisons of selected candidates need separate analysis.

[Exposure and ties](Run18EnvelopeTie.lean). A full-support minimum in dimension $j+1$ occurs at some $0<h\le\log j$ iff $\beta\le p_j$. In this case coexistence with an old support occurs at some such level. [Finite search](Run18EnvelopeTail.lean) attains $T_d$ at an index in $[d,K(p_d))$ using the [floor cutoff](Run18AtlasScore.lean).

[The exact inverse](Run18EnvelopeInverse.lean) gives $D(\beta)>d$ iff $\beta\le T_d$, where $D$ is the least stabilizing dimension. Thus $D$ is nonincreasing, never equals 2, and satisfies $D(\beta)=d+1$ iff $T_{d+1}<\beta\le T_d$. For $\beta>T_2$ it is 1. This also [identifies the global threshold](Run18EnvelopeMinimal.lean) for minimal support.

[Sharp rate](Run18EnvelopeLimit.lean). As $d\to\infty$, $2T_d\log d\to z^\dagger$. For each $q>1$ and all sufficiently large $d$, an index attaining the supremum lies in $[d,d^q)$. [The window theorem](Run18EnvelopeWindow.lean) gives matching lower witnesses and a uniform upper bound at all later indices. This does not prove eventual monotonicity of $p_j$ or uniqueness of the maximizing width.

[26 declarations](InversePeaks18.tsv) · [audit](InversePeaks18Audit.lean). Run `lake build InversePeaks18` and `lake env lean InversePeaks18Audit.lean`.

## A finite dimension test for orders bounded away from one

Let $a=\alpha-1>0$. In dimension $n+1$, write $\Delta_{n+1}(a)$ for the width of the one-large candidate at entropy $\log n$ minus the width of the uniform law on $n$ labels. [All three signs](Run18TerminalSign.lean) agree with those of $1+a-F_n(w_n)$ for $n\ge3$, where $F_n$ is the final support cut in dimension $n+1$, expressed as an order. [The induction criterion](Run18TerminalRelay.lean) now applies directly to this comparison.

Fix $\varepsilon>0$, let $v=\sqrt{z^\dagger/\varepsilon}$ and $K=\max(3,\lfloor v/\varphi(v)\rfloor)$ with $\varphi$ the standard normal density. For **every** $a\ge\varepsilon$, [the two equivalences](Run18TerminalFinite.lean) of Theorem 41 hold in all dimensions from three onward iff they hold through dimension $K+1$. Beyond this point the difference is strictly positive and both reversal tests stabilize. Dimension three is retained as a separate input.

[The uniform threshold](Run18TerminalGlobal.lean) is the greatest $t\ge0$ for which both equivalences hold for every $0<a<t$ in all dimensions. For each $\varepsilon$ take the infimum of the failure orders $a\ge\varepsilon$ in the indicated finite range, adjoining the sentinel `triadOrder - 1`. These values converge to the uniform threshold as $\varepsilon\downarrow0$. They equal it for every positive $\varepsilon$ at or below it. [An actual obstruction](Run18TerminalObstruction.lean) places this threshold strictly below the sentinel.

This result still uses a real infimum. It neither certifies a positive numerical lower bound for this threshold nor identifies it with the conjectured value. The numerical cutoff of Theorem 70 and the full Theorem 41 remain open in Lean.

[35 declarations](TerminalTest18.tsv) · [audit](TerminalTest18Audit.lean). Run `lake build TerminalTest18` and `lake env lean TerminalTest18Audit.lean`.

## A common entropy pair and the onset of permanent drops

[The stronger comparison](Run18ForcedPair.lean) uses the same two entropy levels in every dimension, one depending on $\beta=\alpha-1$ and one equal to $(\log 2)/2$. Fix $0<c<z^\dagger-z_*$. Consider the target support ratio $\exp(c/(2\beta))$ between a lower and a higher positive entropy level.

[The first-dimension limits](Run18ForcedLimit.lean) hold for each of these tests.

* Some level pair forces the target for every choice of the two minimizers, with either a strict or a weak comparison.
* The designated pair forces the strict comparison.
* The chosen test holds at every dimension from the specified dimension onward. This also covers permanent attainment for the existential test of Corollary 38.

For each test, the first dimension $m$ exists for all sufficiently small $\beta>0$, and $2\beta\log m\to z_*+c$. [The error estimate](Run18ForcedUniform.lean) is uniform in $c$ on compact subintervals of the indicated range. This does not assert monotonicity of the finite-dimensional tests.

[Unscaled reversals](Run18ForcedFirst.lean) have a separate one-sided result. For any $t>z_*$, all dimensions with $2\beta\log n\ge t$ have a forced reversal for sufficiently small $\beta$. This leaves the sharper equivalent in Theorem 41 unresolved.

[15 declarations](ForcedDrop18.tsv) · [audit](ForcedDrop18Audit.lean). Run `lake build ForcedDrop18` and `lake env lean ForcedDrop18Audit.lean`.

## When one more label can cause a reversal

[The transfer lemma](Orbit12Transfer.lean) already proves Lemma 67, including a tie between a uniform law and a new law of full support. The old dimension is called $n$ in Lean. [Iteration](Run18RelayChain.lean) now keeps track of which uniform endpoint witnesses the reversal after any number of extensions satisfying the strict endpoint comparisons.

[The one-step equivalence](Run18RelayEquivalence.lean) strengthens the induction in Proposition 68. The vertical coordinate is the order $\alpha$, including the shift by one. Write $b$ for the old threshold, $c$ for the ceiling, $F$ for the last cut in dimension $n+1$ and $e=F(w_n)$. Assume $1<b<c$, $e<b$ and the old reversal rule with its uniform witnesses. The two new signs on $(1,c)$, ordinary reversal iff $e\le\alpha$ and forced reversal iff $e<\alpha$, hold together exactly when

1. $F(u)<F(v)$ whenever $0\le u<v\le w_n$ and $F(v)<e$.
2. $F(u)>b$ at some $u\le w_n$ in the domain.

In particular the strict peak condition is necessary under these hypotheses. At order $b$ a new forced reversal cannot come from the old dimension. [The last-cut reduction](Run18RelaySplit.lean) then supplies the strict peak.

[Interval induction](Run18RelayInduction.lean) · [one feasible competitor as a peak certificate](Run18RelayPeak.lean) · [24 declarations](ReversalTransfer18.tsv) · [audit](ReversalTransfer18Audit.lean). These results require the displayed inputs. The low-dimensional initialization and the numerical hypotheses of the manuscript have not all been verified. Run `lake build ReversalTransfer18` and `lake env lean ReversalTransfer18Audit.lean`.

## How far the support table has to be computed

Let $b=\alpha-1>0$, $v=\sqrt{z^\dagger/b}$ and let $\varphi$ be the standard normal density. [The explicit cutoff](Run18AtlasBase.lean) in Theorem 39 is $R=1+\lceil v/\varphi(v)\rceil$. The proofs also give the smaller sufficient cutoff $K=\max(1,\lfloor v/\varphi(v)\rfloor)$.

[The least cutoff](Run18AtlasStable.lean) $d$ is the maximum of 1 and the support sizes $r$ of minimizers satisfying $r>\lceil e^h\rceil$ at some entropy $h$ in some dimension. For every $n\ge d$, all winning sizes including ties agree with dimension $d$ through $\log d$. Above that entropy the size set is $\{\lceil e^h\rceil\}$. No smaller positive integer satisfies both assertions for all subsequent dimensions.

* [Test for an exception](Run18AtlasTest.lean). Only $2\le r\le K$ need be considered. It suffices to check dimension $r$ at some $0<h\le\log(r-1)$.
* [Sharp rate](Run18AtlasLimit.lean). As $b\downarrow0$, the least cutoff satisfies $2b\log d\to z^\dagger$.
* [Reversals](Run18AtlasReverse.lean). The existence of an ordinary or forced reversal stabilizes at $d$. If one occurs at all, its first dimension is at most $d$.

The test still quantifies over entropy. This batch proves the dimension reduction in Theorem 39. The full ordered enumeration of transition levels, including isolated ties, remains open in Lean.

[19 declarations](SupportAtlas18.tsv) · [audit](SupportAtlas18Audit.lean). Run `lake build SupportAtlas18` and `lake env lean SupportAtlas18Audit.lean`.

## Theorem 198 · both endpoint inequalities and the diagonal exclusion

[Selection.diagonal17_endpoints and PriceSolution.diagonal17_exclude](Diagonal17Conclusion.lean) close the numerical premise of the diagonal argument. The proof uses three strictly ordered positive masses, support size three, a price solution, the affine power stationarity equation with positive coefficient and the single specified diagonal test. It works for $\alpha>1$ without assuming local minimality. The theorem excludes that combination of hypotheses. It makes no assertion of nonexistence from stationarity alone.

For $0<x\le371/192$, $y>0$, $x+y\le385/96$ and $1/8\le t\le1/4$ the [enlarged region estimate](Diagonal18Cells.lean) gives

$$d_{16}(x,y,t)> 0.0000023\,(xy(x+y))^2.$$

Here $d_{16}$ denotes `d16Kernel`. This includes both endpoints. On the original triangle, the [minimum is at an endpoint](Diagonal18Full.lean). See also the [strict interpolation gain](Diagonal18Gain.lean) and [first quantitative bounds](Diagonal17Unconditional.lean).

The proof uses a separate 20,539-site grid, 41,078 endpoint comparisons, 61,617 integer products, 1,136 vector identities, 1,792 weights and 124,416 direct CDF samples. The full sample and weight audit checks 17,751 declarations. The [dependency check](Probe17EndGraph.lean) traces 31,961 required dependencies for endpoint positivity and 31,960 for the three-label exclusion.

### Replaying the diagonal proof

The [standalone builder](make_diagonal17.py) reconstructs the 423 inputs from the tracked tables and sources. [Source manifest](Diagonal17Sources.tsv) · [Sample and conclusion audit digests](Diagonal17Counts.tsv). Python 3.11 or later suffices to reconstruct the inputs. Use Lean 4.16.0 and the pinned Mathlib version for the proof run. From the repository root, with a new output directory, run

```text
python make_diagonal17.py
lake build Grid17Joined Word17Connect Chunk17Vector Fx17Final Diagonal17Quantitative Run18Applications Run18Bonus Run18CellRegion
lake env python make_diagonal17.py diagonal-check --replay
```

The final command is a long computation. The generated modules are separate from the standard Lake targets. The local checks used batched Lean processes. All 423 regenerated inputs were compared byte for byte with those runs. Source reconstruction alone does not check proofs.

## Corollary 38 · largest reversal

The supremum over support ratios is [attained](Run18DropSet.lean). The [uniform law](Run18DropUniform.lean) proves
$2\beta\log\mathcal D_n=\min(T,z^\dagger)-\min(T,z_*)+o(1)$ for $T=2\beta\log n$, including all ties at the two prescribed entropy levels. For $0<c<z^\dagger-z_*$, the [least dimension](Run18DropResult.lean) admitting a ratio at least $\exp(c/(2\beta))$ exists for all sufficiently small $\beta>0$ and satisfies $2\beta\log n_c\to z_*+c$.

[Threshold comparison](Run18DropThreshold.lean) · [mesh error](Run18DropFirst.lean) · [26 declarations](LargestDrop18.tsv) · [audit](LargestDrop18Audit.lean). Run `lake build LargestDrop18` and `lake env lean LargestDrop18Audit.lean`.

### Reading earlier progress entries

The dated or intermediate checks below retain their original hypotheses. Older descriptions of open steps for items 37 and 198 are superseded by the statements linked above.

## Theorem 37 · uniform support law

[Selection.law18_uniform](Run18LawUniform.lean) establishes the uniform error in Theorem 37. For every $\varepsilon>0$ and all sufficiently small $\beta>0$, every minimizing law at every positive feasible entropy in every finite dimension satisfies

$$\left|2\beta\log r-\min\{2\beta\log n,\max\{2\beta h,U((-2\beta\log h)_+)\}\}\right|<\varepsilon.$$

Here $r$ counts the positive coordinates. The quantifier over $\beta$ precedes those over dimension, level and minimizer. This proof does not provide a numerical modulus for the entire range.

[Unique root and monotonicity](Run18LawProfile.lean) · [all varying inputs](Run18LawLimit.lean) · [cost and support at positive limiting depth](Run18CrestResult.lean) · [strict comparison with all other limiting supports](Run18CrestMinimum.lean). The results cover both finite and diverging dimension scales. The last two links give the minimum in the second assertion of Theorem 37.

[14 declarations](UniformLaw18.tsv) · [audit](UniformLaw18Audit.lean). Run `lake build UniformLaw18` and `lake env lean UniformLaw18Audit.lean`.

## Theorem 37 · matching the two vanishing scales

Let $\beta\downarrow 0$, $h>0$, $t=2\beta h\to0$ and $D=(-2\beta\log h)_+\to0$. Suppose only that $\min(z_*,2\beta\log n)\to v$. Then every choice of a global minimizer with support size $r$ satisfies
$2\beta\log r\to v$, including $v=0$. When $v>0$, the minimum also satisfies $W/(h\sqrt{\beta})\to \sqrt v/(1-e^{-v/2})$. The ambient scale itself need not converge.

The proof first averages the two-label price comparison to bound Gaussian width below by $\sqrt{2}\,G(1/2)(1-\sum_i p_i^2)$. The resulting [product bound](Run18GiniGap.lean) excludes a vanishing support scale at bounded normalized cost. This supplies the missing transition case. The full uniform statement is a separate step.

[Width inequality](Run18GiniBound.lean) · [limit for all minimizing choices](Run18GiniMatch.lean) · [36 declarations](GiniLower18.tsv) · [audit](GiniLower18Audit.lean). Run `lake build GiniLower18` and `lake env lean GiniLower18Audit.lean`.

## Theorem 198 · full integer product check

[Word17Joined](Word17Joined.lean) combines all 115 rows. Lean checked 61,617 integer dot products on 20,539 grid points. The row audit covered 4,256 declarations, including the existing `word17_list`. The joint audit added three. The integer identity is unconditional. The real comparison here still takes the binding, weight and sample bounds as inputs.

[Replay script](make_products17.py) · [169 source digests](Products17Sources.tsv) · [per-module audit digests](Products17Counts.tsv). With Python 3.11 or later, run `python make_products17.py` in the repository root to reconstruct the sources in memory. For a full replay in a new directory, use

```text
lake build Grid17Joined Word17Connect
lake env python make_products17.py products-replay --replay
```

The 48 vector pages and 115 row files are generated from published tables. The source checks were run against the original Lean inputs. The replay script does not rely on a precompiled project cache for these 169 files.

## Theorem 37 · explicit bounds in both outer ranges

Set $D=(-2\beta\log h)_+$, $t=2\beta h$ and $T=2\beta\log n$. For every global minimizer of support size $r$ at positive entropy,

* If $0<\beta\le1$ and $D\ge4$, then [exactly two labels are active](Run18ApexFour.lean). At $0<h<\log 2$, the [sharper test](Run18ApexDepth.lean) is $D>2\log(1+2z^\dagger)$.
* If $0<\beta\le1/5$ and either $D\ge4$ or $t\ge4$, then $\min(T,\max(t,U(D)))=t$ and $0\le2\beta\log r-t\le2\beta\log 2$.

[Ratio estimate](Run18ApexRatio.lean) · [effective support cap](Run18ApexCeiling.lean) · [uniform conclusion](Run18ApexUniform.lean) · [14 declarations](OuterBounds18.tsv) · [audit](OuterBounds18Audit.lean). The uniform law over all levels is still incomplete.

## Theorem 37 · location and shape of the support limit

For $0\le d\le z_*/2$, let $U(d)$ be the unique root in $[z_*/2,z^\dagger]$ of

$$I(d,u)=\exp((d+u)/2)-1-u-\sqrt{d}\sqrt{u}=0.$$

For $d\ge z_*/2$, $U(d)=\max(z_*-d,0)$. The two definitions agree. The function is [continuous](Run18CrestContinuous.lean) on the nonnegative axis, [strictly concave](Run18CrestConcave.lean) on the closed root branch, and [strictly increasing to its peak and strictly decreasing to zero](Run18CrestShape.lean). The peak is $U(D_*)=z^\dagger$. The proof uses joint strict convexity of $I$ and a [quadratic lower bound at contact](Run18CrestContact.lean), without differentiating the implicit root.

In the positive finite depth regime below, set $u_*=\min(T,U(D_0))$, with $u_*=U(D_0)$ when $T=\infty$. For any choice of minimizing laws with support size $r$, the [two limits](Run18CrestResult.lean) are

$$2\beta\log r\longrightarrow u_*,\qquad \frac{W}{h\sqrt\beta}\longrightarrow g_{D_0}(u_*).$$

[Uniqueness of the clipped optimum](Run18CrestMinimum.lean) · [47 declarations](SupportCurve18.tsv) · [audit](SupportCurve18Audit.lean). This resolves the scalar uniqueness condition in the preceding release. Uniformity across all scales still requires further work.

## Theorem 37 · minimum at positive finite depth

Let $\beta\downarrow0$, $h>0$, $D=(-2\beta\log h)_+\to D_0\in(0,\infty)$ and $2\beta\log n\to T\in[0,\infty]$. For any choice of global minimizers $p$ at these inputs,

$$\frac{W(p)}{h\sqrt{\beta}}\longrightarrow \min_{0\le u\le T} g_{D_0}(u),\qquad
g_d(u)=\frac{\sqrt{(\sqrt d+\sqrt u)^2+(\sqrt d-\sqrt u)_+^2}}{1-\exp(-(d+u)/2)}.$$

For $T=\infty$ the domain is all nonnegative reals. [Both limits](Run18RaceResult.lean) include attainment of the infimum. [Every cluster point](Run18RaceCluster.lean) of $2\beta\log(r-1)$ for support size $r$ minimizes this cost. The support limit there uses scalar uniqueness, now proved above. The full uniform support law remains open in this formalization.

The [finite error bound](Run18RaceBand.lean) holds for a law with one mass $1-\delta\ge1/2$ and $m\ge1$ equal positive tail masses. With $y=-2\beta\log\delta$, $u=2\beta\log m$, and $N(y,u)$ the numerator of $g_y(u)$, one has

$$N(y,u)-8\sqrt\beta\le\frac{\sqrt\beta W}{\delta}\le N(y,u)+\frac{2\beta}{\sqrt y}.$$

[Small-tail argument](Run18RaceSmall.lean) · [rounded competitors](Run18RaceMove.lean) · [46 declarations](RareCost18.tsv) · [audit](RareCost18Audit.lean).

## Theorem 36 · the largest exceptional support

The upper scale below is attained. Write $s=\sqrt{z^\dagger}$, let $1+d$ be the critical argument and set $D_*=z^\dagger d^2$. For the prescribed inputs

$$h=\exp(-D_*/(2\beta)),\qquad n=\left\lceil\exp(z^\dagger/(2\beta))\right\rceil,$$

minimizers exist for all sufficiently small $\beta>0$. **Every** minimizing support size $r$ at these inputs satisfies

$$2\beta\log r\longrightarrow z^\dagger,\qquad 2\beta\log S_\beta\longrightarrow z^\dagger.$$

[Existence and both limits](Run18RareResult.lean) · [uniform exclusion of the P class](Run18RareUniform.lean) · [finite comparison](Run18RareOpt.lean).

For a law with one mass $1-\delta\ge1/2$ and $m$ equal positive residual masses, put $K=\sqrt{2\log m}$ and $L=\sqrt{-2\log\delta}$. The new estimates are

$$\delta(K+L-8)\le W,\qquad W\le\delta(K+L+2/L)\quad\text{if } L\le K.$$

The [lower estimate](Run18RareRow.lean) holds even for $m=1$. The [upper estimate](Run18RareUpper.lean) allows arbitrary residual masses. It also gives $W\le\delta(2t+1/t)$ with $t=\sqrt{\log(m/\delta)}$ without the comparison of $K$ and $L$.

The [scalar argument](Run18RareSeparation.lean) separates all closed subintervals of $[0,s)$ from the minimum using $a=\sqrt{D_*}$ and the gap $a(x+a)-1+\exp(-(D_*+x^2)/2)$. No numerical optimization or branch selection is required. [67 declarations](RareProfile18.tsv) · [audit](RareProfile18Audit.lean).

## Exceptional support in Theorem 36 · upper bound

Let $S_\beta$ be the [largest support size](Run18DaggerMaximum.lean) among all non-$P$ global minima of order $1+\beta$, allowing all finite dimensions and entropy levels. The default is 1. For every $\beta>0$,

$$2\beta H^*_\beta\le 2\beta\log S_\beta \le \max\{0,z^\dagger+\beta\log(2\pi z^\dagger/\beta)\}.$$

Here $z^\dagger\in(z_*,3)$ is the [unique parameter above $z_*$](Run18DaggerUnique.lean) for which the minimum of $z(1+(v-1)^2)/2-\log(1+zv)$ on $1\le v\le2$ is zero. Its minimizer $1+d$ is unique, with $d(1+z^\dagger(1+d))=1$ and $0<z^\dagger d^2<1/4$.

The proof [splits a secant at the crossing of two affine bounds](Run18DaggerSecant.lean), then [uses the repeated minor masses](Run18DaggerScore.lean). The [finite bound and asymptotic window](Run18DaggerSize.lean) place all limit points in $[z_*,z^\dagger]$. The matching lower bound is proved in [the realization theorem](Run18RareResult.lean). [25 declarations](SupportCeiling18.tsv) · [audit](SupportCeiling18Audit.lean).

## Theorem 35 · The minimum and the last exceptional entropy

Put $\beta=\alpha-1>0$ and let $z_*$ be the [unique positive solution](Run18FloorRoot.lean) of $e^{z/2}=1+z$. A $P$ law is uniform on its support or has equal larger masses and a single smaller positive mass. Let $H^*_\beta$ be the supremum of the entropies at which at least one minimizer in some finite dimension is outside this class, with zero included. Then

$$2\beta H^*_\beta\longrightarrow z_*\qquad (\beta\downarrow0).$$

[Threshold proof](Run18FloorStar.lean) · [finite witness below it](Run18FloorWitness.lean) · [necessary condition for an exception](Run18FloorReduction.lean). The upper bound is uniform in dimension and allows ties. In particular, fix $z_*<z<w$ and take $c=\min(1/4,(z/2-\log(1+z))/z,(w-z)/(4z))$. If $\beta\le 1/4$ and $\beta(13/c+3)^2<w$, every minimum with $2\beta h\ge w$ belongs to $P$.

For any minimizing laws at feasible levels with $2\beta h\to t>0$ and $2\beta\log n\to T\in[t,\infty]$, put $u=\min(T,\max(t,z_*))$. Their width $W$, support size $r$ and largest mass $a$ satisfy

$$\sqrt{\beta}W\to\frac{(1-e^{-t/2})\sqrt u}{1-e^{-u/2}},\qquad 2\beta\log r\to u,\qquad a\to\frac{e^{-t/2}-e^{-u/2}}{1-e^{-u/2}}.$$

[Both cases of the dimension limit](Run18FloorProfiles.lean) follow from a [joint statement](Run18FloorResult.lean) that only needs convergence of the clipped dimension scale, even if $2\beta\log n$ oscillates. [100 declarations](LowerProfile18.tsv) · [axiom check](LowerProfile18Audit.lean).

## Second-order value at a fixed Rényi level

Write $n=m+1$, $K_n=\sqrt{2\log n}$, $k=K_m$, $R=\exp((1-\alpha)h/\alpha)$ and $G(x)=\varphi(\Phi^{-1}(x))$. Let $M_n$ be the maximum of the independent Gaussian selection width at entropy $h$. For every fixed $\alpha>1$ and $h>0$, the following limit refines the fixed-level expansion in Theorem 17.

$$\lim_{m\to\infty}\frac{k}{\log k}\bigl[M_{m+1}-(1-R)K_{m+1}-G(R)\bigr]=-(1-R).$$

[Lean statements](Run18ValueLimit.lean) · [finite residual](Run18ValueResidual.lean) · [limit of its bound](Run18ValueDecay.lean). The dimension parameter in the correction is $m=n-1$.

There is also a [finite estimate](Run18ValueEffective.lean) with no unknown head mass. Assume $m\ge2$, $k\ge1$, $\alpha>1$, $0<h<\log n$ and $(\alpha-1)^2\log n\ge0.92$. Set $L=\sqrt{k^2-2\log k}$ and $D=m^{1-\alpha}/R^{\alpha-1}$. Then

$$\left|M_n-(1-R)L-G(R)\right|\le\frac{\sqrt{2\pi}}{k}+D\left(k+\frac{G(R)}R+\frac{G(R)}{1-R}\right).$$

For a law with one large mass $b$ and $m$ equal positive smaller masses, [the first error term alone](Run18ValueError.lean) suffices for its width with $b$ in place of $R$, assuming only $m\ge2$. The proof bounds the deficit of a shifted maximum by integrating a product-cdf estimate. The remaining assertions of Theorem 17 are tracked separately. [42 declarations](ValueExpansion18.tsv).

## A necessary condition at entropy log 2

Let $n\ge3$, $m=n-1$, $k=\sqrt{2\log m}$, $\lambda=1/(\sqrt\pi\log 2)$ and $c=1/\sqrt{2\pi}$. At entropy $\log 2$, a maximizer with one larger and $m$ equal smaller positive masses can exist at order $\alpha>1$ only if, for **every** $z\ge0$,
$$\alpha-1>\frac{\lambda-(c/\log 2)(e^{-z^2/2}/(1+z^2)+1/(1+k^2))}{k+z}-\frac{2}{k^2}.$$
[barrier18_exclude](Run18BarrierExclude.lean) proves that violating this strict bound excludes that shape from a nonempty maximizing set. [barrier18_profile](Run18BarrierProfile.lean) gives a separate upper bound on the width of any law from one specified mass in $(0,1)$.

With $K_n=\sqrt{2\log n}$, the same necessary condition on the maximizing shape implies the following one-sided estimate, uniformly over the orders for which the shape is optimal at that level.
$$\frac{1}{\alpha-1}\le\frac{K_n+\sqrt{2\log K_n}}{\lambda}-1-\frac{\log 2}{2}+o(1).$$
[Finite bound](Run18BarrierConstant.lean) · [explicit vanishing remainder](Run18BarrierSpeed.lean) · [uniform limit](Run18BarrierLimit.lean). This verifies one direction relevant to the expansion in Theorem 212. The matching bound and the coexistence assertion remain open in this formalization.

[63 checked statements](OrderObstruction18.tsv). Run `lake build OrderObstruction18` and `lake env lean OrderObstruction18Audit.lean`.

## Gaussian grouping and the sharp Shannon bound

The [two-group theorem](Run18MixAppend.lean) applies to arbitrary finite probability vectors $q,r$, with possibly different lengths, and $0<b<1$. It gives
$$W(bq,(1-b)r)\le bW(q)+(1-b)W(r)+\sqrt2\,G(b).$$
The proof uses [invariance under zero padding](Run18MixInject.lean), [independence on disjoint supports](Run18MixFace.lean) and [two successive stop-loss comparisons](Run18MixProduct.lean). The variance-two law and scaling are derived in [MixDifference](Run18MixDifference.lean) and [MixScale](Run18MixScale.lean).

For $H_1(p)=-\sum_i p_i\log p_i$, [mix18_shannon](Run18MixSharp.lean) proves
$$W(p)\le H_1(p)/(\sqrt\pi\log 2)$$
with equality precisely for a point mass or two equal positive masses. On every binary face the exact width is $\sqrt2\,G(p_i)$ for either positive label. Together with [bin18_single](Run18BinarySingle.lean), this covers the statements of Lemma 211. No numerical table enters these results.

[54 checked statements](Shannon18.tsv). Run `lake build Shannon18` and `lake env lean Shannon18Audit.lean`.

## Strict Gaussian contraction and one group in Lemma 211

For independent standard normal coordinates and arbitrary real offsets, [bin18_contract](Run18BinaryContract.lean) proves strict contraction between every two distinct normal quantiles when at least two coordinates are active. [bin18_max_strict](Run18BinaryValue.lean) transfers this to the actual shifted maximum. Writing $X=\max_i(Z_i+a_i)$, at every real threshold $z$,
$$\mathbb E(X-\mathbb EX-z)_+ < \varphi(z)-z\Phi(-z).$$

[bin18_single](Run18BinarySingle.lean) bounds the reward earned on any measurable event of mass $0<b<1$. If label $i$ has mass $bq_i$ on that event, the reward is at most $bW(q)+G(b)$, strictly smaller if $q$ has at least two positive coordinates. Zero masses and auxiliary randomness are allowed. The event need not be independent of the coordinates.

For $G(p)=\varphi(\Phi^{-1}(p))$ with zero endpoint values, [bin18_chord](Run18BinaryProfile.lean) proves
$$\sqrt 2\,G(p)\le\frac{-p\log p-(1-p)\log(1-p)}{\sqrt\pi\log 2}$$
on $[0,1]$, with equality exactly at $0,1/2,1$. These are parts of Lemma 211. The two-group comparison and the general Shannon bound are now proved in [Shannon18](Shannon18.tsv).

[68 checked statements](GroupBounds18.tsv). Run `lake build GroupBounds18` and `lake env lean GroupBounds18Audit.lean`.

## A larger domain and a stronger conditional margin for Theorem 198

For the present 23-by-23 interpolation stencils, [cell18_optimal](Run18CellSharp.lean) gives an exact geometric criterion. Given $A>1/64$ and $B\ge 2$, the whole region $x,y>0$, $x\le A$, $x+y\le B$ can be covered precisely when
$$A\le371/192,\qquad B\le385/96.$$
This concerns stencil coverage. No failure of positivity outside this domain is asserted. The proof chooses the smaller admissible center at ties.

Conditional on the same two real grid enclosures `D17Rounding`, [cell18_region](Run18CellRegion.lean) proves on this enlarged region for every $1/8\le t\le1/4$ that
$$K(x,y,t)>2.3\cdot10^{-6}\,[xy(x+y)]^2.$$
The bound applies also to every covered positive pair. At the two endpoint orders the real part of the analytic continuation of the quotient exceeds the same margin on every covered real point, even on ties. The quotient itself is used only away from the tie lines. [Paired knots](Run18CellProduct.lean) and [new weights](Run18CellWeights.lean) reduce the one-dimensional remainder to $9.12\cdot10^{-8}$.

The [34 checked theorems](CellBounds18.tsv) include both the unconditional geometric statements and the conditional two-dimensional estimate. The remaining table and product checks are separate. Run `lake build CellBounds18` and `lake env lean CellBounds18Audit.lean`.

## A dimension test below one for the maximum

For $b=\alpha-1>0$ and $0<h<\log n$, [poly18_all](Run18PolyFinal.lean) proves that
$$ b^2\log n\ge 0.92$$
suffices for the maximizers to be exactly the $n$ permutations of the one-large law. The first complete and permanent stopping depths are both 1. This improves 1.14. Optimality of 0.92 is open here.

For $0<b\le0.23$, put $f=2/\sqrt\pi$, $R=f+1/(bf)+4bf^3/3$, $E=R\sqrt{2\pi}\exp(R^2/2)$. The [direct test](Run18PolyLaw.lean) is $n>E$. The [exact expansion](Run18PolySeries.lean) implies
$$0<\log E-\left(\frac{\pi}{8b^2}+\frac{1}{b}-\log b+C_0\right)<4.5b,\qquad C_0=11f^2/6+\log(\sqrt{2\pi}/f).$$
The coefficient of $1/b$ in this sufficient threshold has fallen from 2 to 1. This expansion describes the sufficient test. It does not determine the true transition. The [varying-order criterion](Run18PolyWindow.lean) allows the two tests to alternate within one sequence.

The proof combines the [fifth-order exponential estimate](Run18PolyFifth.lean) with a [quadratic displacement bound](Run18PolyTransit.lean). The same bound handles a zero gap. The [scaled middle interval](Run18PolyScale.lean) has matching endpoint bounds. See [30 checked statements](FifthBounds18.tsv). To reproduce this batch run `lake build FifthBounds18` and `lake env lean FifthBounds18Audit.lean`.

## A bound for actual normal CDF samples

[Selection.sample18_real](Sample18Real.lean) applies to $0\le i<64$ and signed integers $c$ satisfying
$$4\nmid c,\quad |c|\le3552,\qquad (|c|<1664\ \text{or}\ 2592\le|c|).$$
With $x_i$ the certified abscissa and $m$ the reflected table code, it gives
$$0\le m\le 10^{36},\qquad |\Phi(x_i-c/192)-m/10^{36}|\le 10^{-57}+3/(4\cdot10^{36}).$$
The [first 104 batches](Sample18Range.lean) contain 1,248 rows with 64 entries each. Symmetry and the separate tail estimate require no additional numerical rows. **The range $1664\le |c|<2592$ is omitted.** This partial result uses 79,872 of 124,416 tabulated entries. The two-dimensional positivity theorem below still requires a complete table and the dot-product verification.

The [standalone check](make_samples17.py) reads the same six Lean input files used in the vector proof. It reconstructs the 104 batches and the axiom queries, checks [116 source digests](Samples17Sources.tsv), and optionally replays Lean. The first command checks only the sources. Run the last two lines for the full sample replay in a new directory. The kernel calculations can take hours. Python 3.10 or newer with the standard library suffices.

```sh
python -B make_samples17.py
lake build +Fx17Final
lake env python -B make_samples17.py sample-check --replay
```

The [axiom report](Samples17Counts.tsv) covers 11,237 theorems. The [dependency test](Sample18Reach.lean) checks that the real-valued bound reaches every one of the 1,248 row proofs, the 9,984 block proofs and 11 specified supporting lemmas. These checks are separate from the default Lake target.

## A smaller all-dimensional sufficient bound for the maximum

Let $b=\alpha-1>0$ and $0<h<\log n$. If
$$ b^2\log n\ge 1.14,$$
then [sharp18_all](Run18SharpFinal.lean) gives precisely the $n$ permutations of the one-large distribution [full18Law](Full18Formula.lean). Both least layer indices are 1. This improves the earlier sufficient constant 2.01. No optimality of 1.14 is asserted.

A second test is $n>E_b$, where
$$R_b=4/\sqrt\pi+\sqrt\pi/(2b),\qquad E_b=R_b\sqrt{2\pi}\exp(R_b^2/2).$$
[The comparison before integer rounding](Run18SharpSave.lean) gives $\log E_{\rm old}-\log E_b>1/b+10/\pi$ for the elementary cutoff based on `peak18Radius`. For every $b>0$,
$$\log E_b=\pi/(8b^2)+2/b-\log b+8/\pi+\log(\pi/\sqrt2)+\log(1+8b/\pi).$$

The key step [couples the two gaps](Run18Pair.lean). For gaps $d,e\ge0$ and upper secant rate $U$, put $c=bU$. The exceptional split implies $ec(1+cd/2)<1$. A [stronger rising secant estimate](Run18Rise.lean) gives $bS^2<9/2$ for the middle slope $S$. Splitting at $2bU^2=1$ yields [one bound on the total displacement](Run18Large.lean). [Applying it at a maximizing law](Run18SharpCut.lean) leads to the new radius.

For $C>\pi/8$, the [explicit dimension cutoff](Run18SharpScreen.lean) is now zero for $C\ge1.14$. Otherwise use $\lfloor E_\delta\rfloor$, where $\delta$ is the smaller of 0.23 and the positive root of $(1.8+8/\pi)\delta^2+2.23\delta=C-\pi/8$. [The sequence tests](Run18SharpInputs.lean) transfer this improvement to the [least common depths and optimal count excess](Run18SharpTransfer.lean). Check the [35 declarations](SharpBounds18.tsv) with `lake build SharpBounds18` and `lake env lean SharpBounds18Audit.lean`.

## Least common depths for a sequence of dimensions

Take any prescribed sequences $a_n>1$ and $h_n\in\mathbb R$. Suppose that the [elementary test](Run18AllInputs.lean) holds for every $n>D$. The [simultaneous theorem](Run18Sequence.lean) determines the first positive layer complete in **every** positive dimension, the least positive layer from which all subsequent layers work in every dimension, and the least integer $K\ge0$ bounding the number of labeled maximizers by $n+K$ everywhere.

Compute the permanent depth $B$ as the maximum of 1 and [the individual permanent depths](Run18Joint.lean) for $1\le n\le D$. For the [first common layer](Run18Simul.lean), test the counts at each depth $1,\ldots,B$ on this same finite set of dimensions and take the first simultaneous hit. Depth zero works exactly when no input is interior. The [optimal excess](Run18Budget.lean) is the maximum of zero and the individual counts minus $n$ up to $D$. The test uses exact comparisons of real numbers and integrals.

Two sufficient conditions give explicit $D$.

* If $a_n\ge1+b$ for fixed $b>0$, use [run18Limit](Run18Envelope.lean).
* If $(a_n-1)^2\log n\ge C>\pi/8$ for $n>N$, take $D=\max(N,D_C)$. For $C\ge2.01$ set $D_C=0$. Otherwise $D_C$ is `run18Limit` at the largest $0<b\le0.23$ satisfying both
$$\pi/8+13b/4+(2+18/\pi)b^2\le C,\qquad 33b/4+2b^2\le C.$$
[The two quadratic formulas](Run18Screen.lean) give this $b$ explicitly. This is a sufficient dimension cutoff. Minimality refers to the two stopping depths and the additive count bound.

Check the [26 declarations](Sequence18.tsv) with `lake build Sequence18` and `lake env lean Sequence18Audit.lean`.

## A strict two-endpoint inequality for signed kernel values

Take $x,y>0$ and the three Gaussian probabilities $a>b>c>0$. Write $U_t=a^t-b^t$, $V_t=b^t-c^t$, $\Delta(r,s)=U_sV_r-U_rV_s$. For $0<r<t<s\le1$ define
$$p=\frac{\Delta(t,s)}{\Delta(r,s)},\qquad q=\frac{\Delta(r,t)}{\Delta(r,s)}.$$
The [ratio lemma](Run18Ratio.lean) shows that $U_t/V_t$ increases strictly. [Both weights](Run18Weights.lean) are positive and $p+q>1$. For $K(t)$ equal to the Gaussian kernel, or the kernel divided by $[xy(x+y)]^2$, [the strict inequality](Run18Field.lean) is
$$K(t)>pK(r)+qK(s).$$
The endpoints may have either sign. [Three weighted mean-value steps](Run18Markov.lean) allow equality in both endpoint comparisons. After subtracting $P U_t+Q V_t$ from the kernel for arbitrary real $P,Q$, the inequality still holds. If this residual takes the same nonnegative value at two orders, [it is strictly above that level between them and strictly below outside](Run18Contacts.lean) on $(0,1]$.

At $r=1/8$, $s=1/4$, [arc18_boost](Run18Bonus.lean) gives the interior lower bound $(p+q)\,3.7\cdot10^{-7}$ for the normalized test on the Theorem 198 grid region **assuming** `D17Rounding`. The general interpolation has no such hypothesis. Check the [19 declarations](Signed18.tsv) with `lake build Signed18` and `lake env lean Signed18Audit.lean`.

## Maximizers and stopping depths at every entropy input

For $n\ge1$, $\alpha>1$ and any real $h$, [run18_fast_roster](Run18AllInputs.lean) returns a finite set equal to the set of **all labeled maximizers**, with its exact cardinality. At $h=0$ the answers are the $n$ vertices. At $h=\log n$ there is only the uniform law. These descriptions agree for $n=1$. Outside $[0,\log n]$ the set is empty. The [endpoint proofs](Run18Edges.lean) also apply to minimizers.

[run18_fast_least](Run18AllInputs.lean) proves two minima for the [specified layer construction](Run18Unified.lean). They are the first complete layer and the first layer from which every layer is complete. Both are zero off the open entropy interval. Inside it, the sufficient test `Run18Easy` includes $(\alpha-1)^2\log n\ge2.01$. Whenever the test succeeds the answer is the $n$ permutations of a one-large law, obtained from one scalar integral, and both depths are one. Otherwise the finite formula uses exact real comparisons and integrals. It does not supply a floating-point stopping tolerance or a uniform computational cost.

Check the [16 declarations](AllInputs18.tsv) with `lake build AllInputs18` and `lake env lean AllInputs18Audit.lean`.

## Endpoint interpolation with no loss of the lower bound

For fixed $x,y>0$ write $K(t)$ for [d16Kernel](D16Kernel.lean). If $0<r<s\le1$ and both endpoint values are positive, then
$$K(t)>\min\{K(r),K(s)\}\quad(r<t<s).$$
[arc18_minimum](Run18Margin.lean) identifies the exact minimum on the closed interval. [arc18_peak and arc18_level](Run18Levels.lean) show strict increase up to one peak and strict decrease afterwards, allowing the peak at an endpoint. Each positive level is attained at most twice on $(0,1]$.

The interpolation step is analytic. For $0<c<b<a\le1$, the vector $(a^t-b^t,b^t-c^t)$ is a linear combination of the analogous vectors at $r$ and $s$ with [coefficient sum strictly greater than one](Run18GapSystem.lean). Rolle's theorem applied to the interpolation error controls its values outside the three nodes. [arc18_strict](Run18Barrier.lean) uses the two free coefficients of the kernel comparison to transfer an arbitrary positive margin.

For Theorem 198, [arc18_margin](Run18Margin.lean) keeps the full endpoint bound $3.7\cdot10^{-7}$ for the normalized test on $1/8\le t\le1/4$. The application **requires** `D17Rounding` on the real grid. The [21 declarations](Interval18.tsv) include this conditional result. The interpolation and shape theorems themselves use no numerical grid. Check with `lake build Interval18` and `lake env lean Interval18Audit.lean`.

## A sharper dimension bound from two-label odds

Let $b=a-1>0$. [peak18_all](Run18OddsFinal.lean) improves the sufficient condition for exactly $n$ one-heavy maximizers and both stopping depths equal to one, uniformly for $0<h<\log n$, to
$$b^2\log n\ge 2.01.$$
For each $C>\pi/8$, [peak18_improved_limit](Run18OddsFinal.lean) allows $C$ in place of $2.01$ in all sufficiently large dimensions, uniformly in $a$. These sufficient bounds strengthen the earlier $4$ and $\pi/4$ estimates. No converse for the optimizers is claimed.

The proof uses the [lower bound on pairwise odds](Run18Odds.lean) and two slope estimates for the **same** pair of positive labels. [peak18_max_bound](Run18OddsCut.lean) applies if a maximizing law fails the one-heavy shape. [peak18_joint_test](Run18OddsLaw.lean) gives the explicit sufficient test $n>E$, where
$$x=\max\{6/\sqrt{\pi}+\sqrt{\pi}/(2b),4/\sqrt b\},\qquad E=x\sqrt{2\pi}\exp(x^2/2).$$
For $0<b\le1/25$, [peak18_expansion](Run18OddsSeries.lean) gives
$$\log E=\frac{\pi}{8b^2}+\frac3b-\log b+\frac{18}\pi+\log(\pi/\sqrt2)+\log(1+12b/\pi).$$
[The remainder](Run18OddsBounds.lean) is positive and at most $12b/\pi$. Check [23 declarations](Odds18.tsv) with `lake build Odds18` and `lake env lean Odds18Audit.lean`.

## Six vector families for the diagonal estimate

[bind17_all](Bind17All.lean) proves the identities between 1,136 packed vectors and the sample and weight tables, including the reflected entries and padding. The [audit](Bind17Audit.lean) covers [5,691 statements](Vectors17.tsv). This proves the representation step. The analytic sample bounds and dot products still have to be joined before the real-valued conclusion for Theorem 198 follows.

This is an optional standalone check, separate from the default Lake target. [make_vectors17.py](make_vectors17.py) uses only the Python standard library. It recovers 48 large literal pages from the published Lean tables and checks the [117 source digests](Vectors17Sources.tsv), including the audit. Run the first line for a read-only check. The last two lines rebuild the dependencies and run the full Lean check. Choose a new output directory. The kernel replay is a long computation.

```sh
python make_vectors17.py
lake build +Chunk17Vector +Fx17Final +Word17Core
lake env python make_vectors17.py vector-check --replay
```

Python supplies numeral literals and compares hashes. The Lean proofs check the packed identities by kernel reduction and combine them in ten blocks. The other 69 files in this check, including the audit source, are published directly.

## When depth one lists every maximizer

Let $b=a-1>0$. For **all** finite dimensions and all $0<h<\log n$, the condition
$$b^2\log n\ge 4$$
suffices for [peak18_uniform](Run18Dimension.lean). There are exactly $n$ labeled maximizers, each with one large probability and all other probabilities equal. [Peak18Exact](Run18PeakLaw.lean) specifies the large mass by the sublevel integral in [full18Head](Full18Formula.lean). The first complete depth and the first permanently complete depth both equal one.

For $0<b\le 0.23$, [peak18_refined](Run18Dimension.lean) permits replacing 4 by
$$R(b)=b^2+b+\tfrac12(3\sqrt b+\sqrt{2\pi}/2)^2.$$
[peak18_eventually](Run18Delta.lean) shows that for each $C>\pi/4$, in every sufficiently large dimension the condition $b^2\log n\ge C$ suffices **uniformly in the order and the interior entropy**. [peak18_envelope](Run18Rate.lean) identifies $\pi/4$ as the limiting scaled logarithm of the elementary upper bound used here. Optimality for the underlying extremal problem is open.

The [range theorem](Run18Peak.lean) also includes $a\ge1.23$ outside dimension three and the previously certified high-order phase in every dimension. Check the [21 declarations](Peak18.tsv) with `lake build Peak18` and `lake env lean Peak18Audit.lean`.

## A finite test for the first dimension with a support decrease

Fix $1<a\le\alpha$ and put $x=3/\sqrt{a-1}$,
$D=1+\lfloor x\sqrt{2\pi}\exp(x^2/2)\rfloor$.
For $n\ge d\ge D$, [jump18_laws](Jump18Law.lean) identifies all minimizing distributions at $0\le h\le\log d$ in dimensions $d$ and $n$ up to padding by zeros and permuting the coordinates. The minimum value and the full set of optimal support sizes are preserved. At $\log d<h\le\log n$, [jump18_high](Jump18High.lean) gives a single permutation orbit of the small-end distribution with $\lceil e^h\rceil$ positive entries.

[jump18_pair](Jump18Pair.lean) preserves the full relation on ordered entropy pairs for ordinary decreases (some choice of minimizers) and forced decreases (every choice). Both entropies must lie in the old range. For each dimension $1\le m\le D$, [jump18_test](Jump18Reverse.lean) tests positivity of the band integral for some integer $2\le k<m$. [jump18_first](Jump18First.lean) proves that the first passing dimension is the absolute first in the given convention. A return of zero certifies absence in every dimension. The underlying roster stores $m-1$.

The bound is uniform over all $\alpha\ge a$ and uses a larger constant than the manuscript's Theorem 39. The test uses exact real comparisons and integrals. The ordered enumeration of all transition entropies remains separate. Check [22 declarations](Reversal18.tsv) with `lake build Reversal18` and `lake env lean Reversal18Audit.lean`.

## Exact counts and stopping tests from occupied bins

For any finite $n$, order $a>1$ and $0<h<\log n$, [run18_total](Run18Total.lean) counts all labeled maximizing laws including ties. A row $(k,l)$ has $k$ highest masses, $l\in\{0,1\}$ middle masses and $m=n-k-l>0$ lowest masses. Admissible rows satisfy $1\le k<\lceil\exp h\rceil$. [run18_bijection](Run18Rows.lean) associates each maximizing law in the row with one winning parameter and one choice of labels. Binary rows use the single parameter $1/2$.

At depth $d$ let $c_{kl}$ count occupied half-open bins of the row, using the existing endpoint and open interval tests. Set $w_{k0}=\min(1,c_{k0})$ and $w_{k1}=c_{k1}$. [run18_tally](Run18Occupied.lean) proves that at **every** depth the number of distinct laws in the layer equals
$$\sum_{(k,l)}\binom nk\binom{n-k}{l}w_{kl}.$$
The formula uses occupancy alone, avoiding the construction of the selected points and their permutations. The occupancy tests still use real integrals and exact comparisons. [run18_least](Run18Stop.lean) recovers both the first complete layer and the least depth after which all layers are complete. At any complete depth the total number of maximizers is at most $2^n+n2^{n-1}d$.

[run18_collision_iff](Run18Collision.lean) gives a second criterion. At positive depth $d$, the list is complete exactly when $u\mapsto\lfloor du\rfloor$ is injective on the winning roots of each row separately. [Integer refinement](Run18Refine.lean) preserves completeness. [run18_band_count](Run18Single.lean) reduces the sum to one row in the explicit interior bands, and the final band has first and permanent stopping depths both equal to one. Check the [51 declarations](MaxCount18.tsv) with `lake build MaxCount18` and `lake env lean MaxCount18Audit.lean`.

## Explicit maximum multiplicities in each entropy band

Put $b=a-1>0$ and assume $b(1+\log n)\le 1/400$. For every integer $1\le j<n$ set
$$E=\exp(-1/(25b)),\qquad g=4E/(bn).$$
[tail18_exponential](Tail18Gap.lean) proves $\log j+g<\log(j+1)$. For $\log j+g\le h\le\log(j+1)$ with $h<\log n$, [tail18_bands](Tail18Final.lean) proves the following simultaneous conclusions.

* If $j+1<n$, every maximizing law has **exactly** $j$ copies of $x$, one of $y$, and $n-j-1$ of $z$, with $0<z<E/n^2\le y<x$. Different winning mass triples may still be possible.
* If $j+1=n$, each extremum has exactly $n$ labeled laws. The maximum has one small mass and the minimum one large mass. [Tail18Last.both](Tail18Model.lean) gives both sets by exact sublevel integrals.

[tail18_count](Tail18Delete.lean) uses Jensen on two complementary blocks. A [curvature argument](Tail18Split.lean) forces the lowest mass below the cutoff. [tail18_shape](Tail18Shape.lean) then pins down all multiplicities. The sharper entropy test allows equality at the two-block threshold. [tail18_maximum](Tail18Effective.lean) gives a second criterion with a polynomial gap. These are sufficient conditions. The constants differ from those of Theorem 26 in the draft. The bands leave small intervals above the logarithms untreated. Check all [31 declarations](EntropyBands18.tsv) with `lake build EntropyBands18` and `lake env lean EntropyBands18Audit.lean`.

## An exact low-order minimum in every dimension

Fix $n>1$ and $\varepsilon>0$. [full18_explicit](Full18Count.lean) provides a single $b>1$ for **all** $1<a<b$ and $\varepsilon\le h<\log n$. The minimizing laws are exactly the $n$ choices of one heavy label of mass $x$ with the other masses all equal to $(1-x)/(n-1)$. In particular $1/n<x<1$. The [formula](Full18Formula.lean) adds to $1/n$ the length of the set of $t\in(1/n,1)$ satisfying $t^a+(n-1)((1-t)/(n-1))^a<\exp((1-a)h)$.

[Uniform separation from the boundary](Full18Interior.lean) allows a [curvature test on each optimizer](Full18Window.lean). [Shape and its converse](Full18Shape.lean) then give a single orbit under permutations. This proves the qualitative low-order minimum statement for levels bounded away from zero. The proof uses an integral for the mass, and gives no numerical value for $b$ or explicit scale as $h$ tends to zero. Recheck the [21 declarations](LowOrder18.tsv) with `lake build LowOrder18` and `lake env lean LowOrder18Audit.lean`.

## Full support uniformly away from zero

Fix a positive finite dimension $n$ and $\varepsilon>0$. [grow18_renyi_full](Grow18Renyi.lean) proves that for some $b>1$, simultaneously for **all** orders $1<a<b$ and entropy levels $h\ge\varepsilon$, every global minimum of Gaussian selection width has all $n$ coordinates positive. [grow18_full](Grow18Cuts.lean) gives the corresponding assertion for entropy maximizers at any fixed width $w\ge\varepsilon$. In particular the support cut increment is strictly positive on the entire punctured width interval, including its right endpoint. For each $n$, the separation from zero is uniform over all the support thresholds and widths bounded below by $\varepsilon$. This supplies the positivity step of Theorem 43. The proof gives no numerical value of $b$ or finite monotonicity partition.

The proof starts with [a strict improvement](Grow18Improve.lean) at any nonvertex law on a proper face. A perturbation raises Shannon entropy and lowers width. The [balance estimate](Grow18Balance.lean) also covers a uniform law on its support, where the linear gain vanishes. A uniform tangent bound at order one and compactness yield the common order interval. The [40 declarations](FullSupport18.tsv) can be checked with `lake build FullSupport18` and `lake env lean FullSupport18Audit.lean`.

## The support cutoff is strictly above one

[seed18_cutoff](Seed18Positive.lean) strengthens the uniform cutoff to $1<c<2-4/(3\sqrt{3})$. For every order $a>1$ sufficiently close to one, consider the Rényi entropy of $(2/3,1/3,0)$. All three-dimensional global minimizers at that entropy have **three** positive coordinates, although two are feasible. The proof uses a strict Shannon improvement by an exponentially small third mass, one-coordinate Gaussian exponential moments and a dual price gap. The new result is qualitative and supplies no numerical lower bound above one.

The [22 declarations](SupportSeed18.tsv) can be checked with `lake build SupportSeed18` and `lake env lean SupportSeed18Audit.lean`.

## Diagonal grid for Theorem 198

[Grid17Joined](Grid17Joined.lean) proves `grid17_rows` unconditionally. The 115 checked rows cover 20,539 nodes and both endpoint orders, for **41,078 integer residual tests**. The proof also checks the integer root enclosures used in those tests. The [audit index](EndpointRows18.tsv) lists 4,255 row declarations and three assembly theorems. To reproduce, run `lake build EndpointRows18` then `lake env lean EndpointRows18Audit.lean` with the pinned toolchain.

**Remaining hypothesis.** [grid17_rounding and grid17_interval](Grid17Joined.lean) still assume `Bound17Values grid17Vector`. This is the link to the actual real-valued samples. The integer calculation alone does not prove the strict positivity of the real kernel or the unconditional exclusion in Theorem 198.

## A uniform cutoff for the minimum feasible support size

For every Rényi order $a>1$, consider the assertion that **every** global width minimizer has exactly $\lceil e^h\rceil$ positive coordinates at every feasible entropy $h$ in every positive finite dimension. [cut18_exact](Cut18Exact.lean) proves that this assertion holds exactly for $a>c$, with one constant $1\le c<2-4/(3\sqrt 3)$. The cutoff is attained by a single adjacent insertion in dimension $j+1$. For that same $j\ge2$, each $1<a\le c$ has some $0<h\le\log j$ where full support and a support of size at most $j$ both minimize. The entropy can vary with the order. This tests support size, independently of shape or the number of support reversals.

[cut18_peak_error](Cut18Tail.lean) gives an elementary uniform approximation by one adjacent insertion in dimension at most $d$. For integer $d\ge6$ the shortfall is strictly less than $9/(2\log d-\log(4\pi\log d))$. [cut18_shortest](Cut18Sharp.lean) identifies $c-1$ as the least common nonnegative integration limit for the support cuts with $2\le k<n$. The [paper's upper limit](Cut18Bound.lean) is therefore sufficient. The proofs do not compute the maximizing insertion or the numerical value of $c$.

The eight proof files have [32 audited declarations](CutUniform18.tsv). Run `lake build CutUniform18` and `lake env lean CutUniform18Audit.lean` for this group.

## Quantitative diagonal comparison

[Diagonal17Barrier](Diagonal17Barrier.lean) proves that a strict lower bound of the form $P(a^t-b^t)+Q(b^t-c^t)$ propagates from two orders to every order between them, for arbitrary real $P,Q$ under the stated ordering and logarithmic slope hypotheses. For the Gaussian diagonal kernel $K$, [d17_dyadic](Diagonal17Dyadic.lean) gives a grid-independent bound. If $x,y>0$, $0<r\le 1/2$ and $K(x,y,r),K(x,y,2r)>M\ge0$, then $K(x,y,t)>M/2$ throughout $[r,2r]$.

**Conditional application to Theorem 198.** Write $R=K(x,y,t)/[xy(x+y)]^2$. On $0<x\le23/12$, $0<y\le4$, $x+y<4$, [the enclosure assumption](D17Reduction.lean) implies

* $R>3.7\cdot10^{-7}$ at $t=1/8,1/4$ by [two-step interpolation](Diagonal17Margin.lean).
* $R>1.85\cdot10^{-7}$ for every $1/8\le t\le1/4$ by [dyadic comparison](Diagonal17Quantitative.lean).

The four finite checks needed for the enclosure are still pending. The bounds above concern the normalized kernel. The unscaled bounds vanish at ties. Build with `lake build DiagonalMargin17`. See the [13 declarations](DiagonalMargin17.tsv) and [axiom report entry point](DiagonalMargin17Audit.lean).

## First exact layer and permanent stopping layer for all maximizers

For $n\ge1$, $\alpha>1$ and $0<h<\log n$, use left-closed, right-open bins $[j/d,(j+1)/d)$. The [boundary test](Upper17Pick.lean) keeps a winning left endpoint with positive angle before selecting from the open bin. With $L$ the input-defined length in [Upper17Length](Upper17Length.lean), the new sufficient bound is

$$D=\left\lceil\frac{1}{2L}\right\rceil=\left\lceil\frac{d_0}{2}\right\rceil.$$

[upper17_disjoint](Upper17Tight.lean) recovers all maximizers at every $d\ge D$. This halves the earlier sufficient bound up to rounding. Let $N_d$ be the number of distinct distributions after expanding all permutations and removing duplicates. Every reported distribution is an actual maximizer at every layer. [The size criterion](Upper17Roster.lean) therefore gives exact recovery precisely when $N_d=N_D$.

* The [first exact layer](Upper17First.lean) is the least $1\le d\le D$ with $N_d=N_D$.
* The [permanent stopping layer](Upper17Stable.lean) is one plus the largest $1\le d\le D$ with $N_d\ne N_D$, taking the maximum of the empty set to be zero.

Both are proved minimal for this mesh. No nesting assumption is needed. Before permutations, the first exact layer $d$ uses at most $2(\lceil e^h\rceil-1)d$ representatives. These formulas use exact integrals and equality tests on real numbers. They do not provide a certified floating-point algorithm. [Finiteness](Upper17Finite.lean) also covers the endpoints and infeasible entropy levels.

Run `lake build UpperStopping17` for 7 proof modules, [25 statements](UpperStopping17.tsv) and [the audit](UpperStopping17Audit.lean).

## All 1,792 Gaussian weight bounds

[weight17_error](Weight17Actual.lean) proves an absolute error at most $10^{-36}$ for every one of the 28 × 64 **actual** fixed-point weights, with no table assumptions. Seven source modules verify 224 blocks of eight weights by kernel reduction and combine them into 28 rows. Both 672-step recurrences are checked at each weight. The [integer tests](Fx17Nat.lean) reject any calculation in which a state reaches zero.

[weight17_interval and weight17_exclude](Weight17Actual.lean) now require **four** further checks for Theorem 198. These are the endpoint residuals, the dot products, agreement of all six vector families with the same weight and CDF tables, and the 124,416 reduced CDF samples. The numerical workers run separately from the full clean rebuild.

Run `lake build DiagonalWeights17` for 8 proof modules, [259 statements](DiagonalWeights17.tsv) and [the audit](DiagonalWeights17Audit.lean). This target includes the numerical work for all weights.

## Checking packed operands in small blocks

[Chunk17Split](Chunk17Split.lean) proves how to reconstruct a base-$2^{384}$ integer from 28 blocks of 64 coefficients. The reverse encoding uses blocks in the opposite order. [Chunk17Vector](Chunk17Vector.lean) proves that the block tests, together with a strict size bound ruling out any additional leading digits, suffice to identify the full operand. The tests may run in four groups of seven blocks.

Run `lake build DiagonalBlocks17` for 2 proof modules, [10 statements](DiagonalBlocks17.tsv) and [the audit](DiagonalBlocks17Audit.lean). This establishes the block method. The full set of 1,136 identities between encoded operands and sample vectors is still being checked. Theorem 198 remains conditional on the five numerical inputs below.

## Fixed-point Gaussian tests in the kernel

[fx17_interval](Fx17Final.lean) replaces the two rational sampling hypotheses by integer tests on 1,792 weights and 124,416 CDF entries. All five premises can now be checked with integer arithmetic. **The endpoint theorem remains conditional on the actual tables.** This target proves the correctness of the tests. It does not assert that the tables have passed.

[Fx17Nat](Fx17Nat.lean) uses a 672-step recurrence with scale $10^{180}$, a positive offset, and a zero state that propagates failure. A positive final state rules out a saturated subtraction on the entire path. Each local error is at most three units. [Exponential-series weights](Fx17Series.lean) bound their total contribution by $3e^{200}/10^{180}\le 10^{-80}$ [after rescaling](Fx17Bound.lean). The resulting errors for the [two polynomials](Fx17Cdf.lean) and the [slope](Fx17Slope.lean) are bounded by $10^{-75}$ and $10^{-70}$ respectively. The integer comparisons allow $3/(5\cdot10^{36})$ in value units.

Run `lake build DiagonalInteger17` for 11 proof modules, [35 statements](DiagonalInteger17.tsv) and [the audit](DiagonalInteger17Audit.lean). The numerical jobs and the full clean rebuild run separately.

## Removing repeated Gaussian arguments

[Fold17Join](Fold17Join.lean) combines the interval number $k$ and signed shift $m$ into $c=2592-192k-m$. In every case $c$ is nonzero modulo four. [Reflection and translation](Fold17Table.lean) identify coincident arguments, and [the tail bound](Fold17Tail.lean) permits the zero code in the left tail. Only the 1,944 positive indices below 2,592 that are not multiples of four require rows. This leaves $1944\times64=124416$ CDF entries.

[fold17_rounding](Fold17Join.lean) is conditional. The reduced table must still satisfy the rational tests and reproduce all packed operands. The weight, product and endpoint tests are unchanged. Run `lake build DiagonalFold17` for 3 proof modules, [10 statements](DiagonalFold17.tsv) and [their audit](DiagonalFold17Audit.lean).

## A finite arithmetic criterion for the diagonal test

[rat17_interval and rat17_exclude](Rat17Final.lean) replace the analytic sampling hypothesis by five finite conditions. [The two Gaussian polynomials](Rat17Gauss.lean) have 672 terms each and use a [60-place rational normalizer](Rat17Constant.lean). Both errors are at most $10^{-57}$ for $|x|\le20$. For $|t|\le14$, [a denominator bound](Rat17Ratio.lean) and [a cancellation identity](Rat17Weight.lean) give a $10^{-54}$ weight error. [Rat17Cast](Rat17Cast.lean) transfers the estimates to tests over the rationals.

**Theorem 198 is still conditional.** The remaining inputs are the residuals for both endpoints (`Bound17Rows`), the packed dot products (`Word17Rows`), the identity of the packed operands with the sample tables (`Word17Binding`), and the rational bounds for the weights and shifted CDF values (`Rat17Weights`, `Rat17Columns`). The rational tolerance is $3/(4\cdot10^{36})$. Numerical cross-checks do not establish these hypotheses in Lean.

Run `lake build DiagonalRational17` for 8 proof modules and [the audit](DiagonalRational17Audit.lean). The [index](DiagonalRational17.tsv) lists 28 statements. The full clean rebuild is separate.

## Reflection halves the Gaussian table

[half17_rounding](Half17Fill.lean) requires direct CDF estimates only on the first 14 quadrature intervals. The identity $\Phi(-x)=1-\Phi(x)$, the symmetry of the nodes, and the pairing of opposite shifts reconstruct the other 14. This leaves 772,352 direct CDF checks and 1,792 weight checks. [Word17Connect](Word17Connect.lean) requires all six families of packed integers to use these same samples.

The full numerical hypotheses are still open. Run `lake build DiagonalMirror17` for 4 proof modules and [the audit](DiagonalMirror17Audit.lean). The [index](DiagonalMirror17.tsv) lists 15 statements.

## Certifying the finite sums with integer dot products

[dot17_rounding](Dot17Table.lean) reduces the sample part of the proof to 1,792 weight bounds, a shared set of univariate Gaussian CDF bounds and 61,617 dot products. The formulas use only 862 distinct shifts, so the CDF table has 1,544,704 entries. With scale $10^{36}$, [the product error](Dot17Error.lean) is at most $41\cdot10^{-36}$ per summand.

[pack17_rounding](Pack17Grid.lean) provides a second way to check the dot products. Pack the weighted first vector and the second vector in opposite directions at base $2^{384}$. A single digit of the product recovers the exact dot product. [The carry bound](Pack17Split.lean) applies to all 1,792 entries. Both packed operands must match the same sample tables.

**Open in Lean.** The generic reductions are proved. The full numerical tables and their connection to the analytic values still require verification. Theorem 198 remains conditional. Earlier sections below give the analytic estimates and the original obligations.

Run `lake build DiagonalProducts17` for 7 proof modules and [the audit](DiagonalProducts17Audit.lean). The [index](DiagonalProducts17.tsv) lists 16 statements. The separate full-project rebuild is in progress.

## How the finite sums imply diagonal positivity

[bound17_rounding](Bound17Grid.lean) now splits the remaining proof of `D17Rounding` into two independent checks on the **same** table of triples.

* [Bound17Rows](Bound17Grid.lean) checks the two final output codes at each site by exact arithmetic given three derivative enclosures. The underlying [integer comparison](Bound17Core.lean) clears the denominators, allows the shifted coordinates to have either sign and reuses the certified Gaussian probability enclosures.
* [Bound17Values](Bound17Grid.lean) requires each of 61,617 finite sums to be within $1.5\times10^{-28}$ of its encoded value. [bound17_box](Bound17Box.lean) combines this allowance with the analytic integration error to enclose the actual derivative within $2\times10^{-28}$.

Together these assumptions imply strict positivity throughout the triangle $0<x\le23/12$, $0<y\le4$, $x+y<4$ and for all $1/8\le t\le1/4$. The new results include the implication and the exact node arithmetic. **The two table-wide hypotheses are still open in Lean.** A separate interval computation is a diagnostic only.

Run `lake build DiagonalTransfer17` for 7 proof modules and [the audit](DiagonalTransfer17Audit.lean). The [index](DiagonalTransfer17.tsv) lists 11 declarations.

## A certified finite quadrature for the three profile derivatives

[quad17_approx and quad17_profile](Quad17Final.lean) prove a uniform absolute error of $10^{-30}$ for every real pair of shifts, with no grid hypothesis. The three derivatives in the diagonal test reduce to evaluations of

$$g(a,b)=\int_{\mathbb R}\varphi(t)
  \left(t+\frac{\varphi(t)}{\Phi(t)}\right)\Phi(t+a)\Phi(t+b)\,dt.$$

The [fixed sum](Quad17Mesh.lean) uses 28 intervals of length one on $[-14,14]$ and the same 64 [rational nodes and weights](Quad17Data.lean) on each. Lean checks the 128 moment errors for degrees 0 through 127 by integer arithmetic in the kernel, with a bound of $10^{-40}$ each. [The relative lower bound](Quad17Strip.lean) excludes zeros of the CDF on $|\Im z|\le 1$. [Cauchy estimates](Quad17Series.lean) and the [local integration bound](Quad17Transfer.lean) give error at most $10^{-32}$ per interval. [Both infinite tails together](Quad17Tail.lean) cost at most $3\cdot10^{-40}$.

The 1,792 terms still use real density and CDF values. This result certifies the quadrature rule. The table of rounded diagonal test values in Theorem 198 still needs its own proof.

Run `lake build ProfileQuadrature17` for 11 proof modules and [the audit](ProfileQuadrature17Audit.lean). The [index](ProfileQuadrature17.tsv) lists 39 declarations. The full-project rebuild remains in progress.

## Manuscript cross-check

The [all-dimensional finiteness theorem](Upper17Finite.lean) and [stopping formula](Upper17Final.lean) below are unconditional. [Theorem 198](D17Reduction.lean) still needs real bounds for the diagonal grid. Earlier sections below record the progress at each stage.

[Paper17Faces](Paper17Faces.lean) matches Lemmas 44, 45, 51, 113 and Theorem 170 by specialization of the stronger fixed-face theorem. If three active offsets are strictly ordered, so are the corresponding masses, and the law cannot be a constrained local minimum. This covers offsets $(x,0^m,-y)$ for every $x,y>0$, positive integer $m$ and order $\alpha>1$. A common translation puts the offsets in the coordinates $(0,(-x)^m,-(x+y))$ used by the formalization. Theorem 170 follows in every support size. These are implications of a single stronger result. They do not independently validate the older numerical arguments in the manuscript.

Run `lake build FaceExclusions17` for the [three declarations](FaceExclusions17.tsv) and [audit](FaceExclusions17Audit.lean). In the 215-item comparison, 21 statements are now matched in full, 44 in part and 150 still await verification. This count concerns the correspondence with the paper, including stronger proofs. The separate clean rebuild remains in progress.

## All global maximizers form a finite set

**[upper17_finite](Upper17Finite.lean)** proves finiteness in every nonempty finite dimension, at every order $\alpha>1$ and real entropy level $h$. The set includes all permutations and all ties. It is empty for infeasible levels. This closes the regularity and three-label cases left open in the earlier stopping criterion below.

### Exact recovery from the input

For $0<h<\log n$ the following construction uses bounded-interval indicator integrals in addition to the Gaussian integrals in the original scores. Write $H_r(a,b)$ for [upper17Hit](Upper17Split.lean), the positive-depth test on a three-level row. All intervals in this test are open. Let $|P|$ denote the length of the part of $(0,1)$ where predicate $P$ holds. Compute

$$
B(s) = \left[ \exists r:\ \left|a\mapsto
    \left|b\mapsto H_r(a,b)\land H_r(b,\min(1,a+s))\right|>0\right|>0\right],
\quad L=\left|t\mapsto\neg B(2t)\right|,\quad d_0=\lceil1/L\rceil.
$$

The row search is finite. By [upper17_detect](Upper17Detect.lean), $B(s)$ detects two distinct winning angles less than $s$ apart in the same row. [upper17_length](Upper17Length.lean) gives $2L=\Delta$ including the default value $\Delta=2$ when no such pair exists. [upper17_all and upper17_list](Upper17Final.lean) prove $L>0$ and exact recovery at every integer layer $d\ge d_0$. The list at $d_0$ needs at most $2(\lceil e^h\rceil-1)d_0$ entries before permutations. The definition of $d_0$ takes only $(n,\alpha,h)$, with no input oracle for maximizers or lower bound on separation.

This is an exact-real formula. In particular it compares lengths to zero. It provides a sufficient layer, with no claim of minimality or of a certified floating-point stopping test. Finiteness here concerns global maximizers. It supplies no bound on the number of nonwinning stationary roots in Theorem 20.

### Proof outline and audit

1. [A uniform Taylor estimate](Upper17Taylor.lean) makes the translated Gaussian CDF an [analytic curve in the space of bounded continuous functions](Upper17Shift.lean). Integrating products of these translates against two fixed weights gives [analytic power and width functions](Upper17Analytic.lean).
2. Along a ray the largest mass increases with positive derivative and the smallest decreases with negative derivative. Differentiating total mass eliminates the middle derivative. [The radial power derivative](Upper17Radial.lean) is positive even at the two ties, so the [regularity theorem](Upper17Smooth.lean) is unconditional.
3. [Compactness and the identity theorem](Upper17Extend.lean) would continue an infinite winning row past both ties. [The multiplicity restriction](Upper17Cross.lean) then forces all three blocks to be singletons. In dimension three the two endpoint widths would both attain the maximum. [Strict comparison to the smaller endpoint](Upper17Three.lean) contradicts this.

Run `lake build UpperFinite17` for 19 proof modules and [the audit](UpperFinite17Audit.lean). The [index](UpperFinite17.tsv) lists 61 statements. The full-project clean rebuild remains in progress.

## Finite maximizer sets and an explicit stopping criterion

For $1<\alpha$ and $0<h<\log n$, remove the redundant angular coordinate on two-level rows. On each remaining row, take distances between distinct winning angles. Define $\Delta$ as the infimum of the union of those distances and $\{2\}$. [upper17_finite_iff and upper17_explicit](Upper17Stop.lean) prove that the maximizers, including all label permutations, form a finite set exactly when $\Delta>0$. A certified same-row separation $\delta>0$ suffices for exact recovery on every mesh with $d\ge\lceil 2/\delta\rceil$. This criterion still depends on separation information.

[The first mesh suffices](Upper17Region.lean) if $n\le 2$, $\alpha\ge 2-4/(3\sqrt3)$, $n\ne3$ and $\alpha\ge1.23$ together, or in the specified high-entropy windows. [Upper17Rank](Upper17Rank.lean) adds $n>N(U(\alpha-1))$ and gives an elementary upper bound for that cutoff. [Entropy endpoints](Upper17Edge.lean) are finite separately.

[upper17_rigidity](Upper17Rigidity.lean) proves a conditional result. Assuming continuity, real analyticity and a nonvanishing radial derivative as in [Upper17Smooth](Upper17Extend.lean), an infinite row forces $n=3$ and all three multiplicities to equal one. The proof uses analytic continuation past both ties. This batch does not establish these assumptions for every Gaussian row or settle the remaining three-label case.

Run `lake build UpperAngles17`. The [index](UpperAngles17.tsv) and [audit](UpperAngles17Audit.lean) cover 40 statements in 13 proof modules.

## Theorem 198 now reduces to real enclosures at 20,539 grid sites

**Partial proof.** Put $V=xy(x+y)$ and $Z_t=\mathtt{d16Kernel}(x,y,t)/V^2$ off the three tie lines. For both $t=1/8$ and $t=1/4$, [d17_analytic](D17Analytic.lean) proves the bounded complex extension used for interpolation. The new argument includes [a Gaussian second moment](D17Moment.lean), [the real derivative formula for signed gaps](D17Trace.lean) and [complex norm estimates](D17Bound.lean). These results have no grid accuracy assumption.

[The six tables](D17Rows.lean) contain one pair of integers per site. Lean checks the integer ranges and horizontal and vertical comparisons by kernel reduction. [D17Rounding](D17Reduction.lean) still requires the actual $Z_t$ at each shifted site to be within $10^{-10}$ of the corresponding scaled integer. **These 41,078 real inequalities remain open.** The table entries alone cannot establish them.

Under precisely that assumption, [d17_interval](D17Reduction.lean) proves strict positivity on $0<x\le 23/12$, $0<y\le 4$, $x+y<4$ for every $1/8\le t\le 1/4$. The same file gives the resulting conditional three-label exclusion from stationarity and the diagonal condition. The older inverse-Hessian and angular certificates concern different expressions.

Run `lake build DiagonalGrid17` for 25 proof modules and [the audit](DiagonalGrid17Audit.lean). The [index](DiagonalGrid17.tsv) lists 185 declarations. The independent full-project rebuild is in progress.

## Theorem 71 holds without either threshold

For every finite dimension and Rényi order $\alpha>1$, a sorted global minimizer, or a sorted local minimizer on its fixed support, belongs to $P$ or $Q_r$. Here $r$ is its actual support size. The $P$ branch has support $\lceil e^h\rceil$, with at most one smaller positive entry. The strict $Q_r$ branch has one large entry and $r-1$ equal smaller entries. All unused coordinates vanish. Uniform laws and support sizes one and two are accounted for by $P$ whenever the alternatives overlap.

The earlier [Selection.theorem71](List12Endpoint.lean) already supplied sufficient thresholds and was missing from the correspondence table. [paper16_local, paper16_global and theorem71_uniform](Paper16Ends.lean) give the unrestricted version, the sorted block formulas, and the original quantifiers. Uniqueness within each family at fixed entropy and index still permits ties between families.

Run `lake build Ends16` for the [four results](Ends16.tsv) and [audit](Ends16Audit.lean). The table below now has 16 matched items out of 215. Theorem 198 is still partial.

## Theorem 198 reduces to two tests in the gap variables

**Partial proof.** There is no assumed local minimum in the following argument. [d16_span and d16_one](D16Single.lean) reduce the diagonal condition on three positive labels to the direction $(y/x,-1-y/x,1)$ in descending mass order. [d16_iff](D16Fail.lean) proves the sign equivalence, including equality. Here $x,y$ are the consecutive price gaps, and zero coordinates are allowed outside the support.

[PriceSolution.d16_localize](D16Window.lean) shows that any putative counterexample with $\alpha>1$ satisfies all of

* $1.135<\alpha<2-4/(3\sqrt{3})-4.5\cdot10^{-14}$ and $h<\log 3-0.00000036$,
* $0<x<16/9$, $y>0$, $0.006<x+y<4$, plus the mass and log-ratio bounds in `D16Domain`,
* at least one nonpositive value of `d16Kernel` at **$t=1/8$ or $t=1/4$**, where $t$ denotes the order shift.

The [two-endpoint principle](D16Kernel.lean) holds throughout the positive quadrant. The [polynomial form](D16Eighth.lean) reuses three positive eighth roots for both tests. Only the numerator is polynomial in its inputs. The inputs still involve Gaussian integrals.

**Remaining proof obligations.** The two universal inequalities `D16Check (1/8)` and `D16Check (1/4)` are hypotheses of `d16_exclude_of_checks`. The numerical mesh for the inverse Hessian in Theorem 180 does not certify this diagonal kernel. The external replay linked above supplies no Lean proof of these hypotheses.

Run `lake build Diagonal16` for 17 modules and [the audit](Diagonal16Audit.lean). The [index](Diagonal16.tsv) covers 50 results, including the conditional implication. The full independent rebuild is ongoing.

## Recovering all maximizing laws from finite sets

For $n\ge 1$, $\alpha>1$ and $0<h<\log n$, put $B=\lceil\exp h\rceil$. At each positive resolution $d$ the construction uses at most $2(B-1)d$ cells before permutations. Each cell is an overlapping interval in a single row of [the multiplicity table](Fill15Upper.lean). Its endpoints are $\max(0,(j-1)/d)$ and $(j+1)/d$, $0\le j<d$. The overlap covers winners exactly on internal boundaries.

* [upper16_sound and upper16_complete](Upper16Cell.lean) show that every retained cell supplies an exact winner. Every winning angle has a representative in its row at distance less than $2/d$.
* [upper16_classify](Upper16Limit.lean) recovers the full set as the closure of the union over **any tail** of the meshes, including permutations.
* [upper16_uniform and upper16_stabilizes](Upper16Finite.lean) give uniform coverage in the space of laws. The finite meshes eventually equal the entire maximizing set if and only if that set is finite.

The bound $2/d$ applies to angles. The uniform statement for probabilities is qualitative. The construction uses exact real integrals and sign tests. It supplies neither a computable stopping index nor a general proof of finiteness.

Run `lake build Upper16` for the five new source modules and their [axiom report commands](Upper16Audit.lean). The [index](Upper16.tsv) lists the 20 audited results. The independent full rebuild is still in progress.

## Two positive probability values suffice at every minimum

For every finite dimension $n\ge 1$ and Rényi order $\alpha>1$, each minimum of `gaussianWidth` at prescribed Rényi entropy has **at most two distinct positive coordinate values**. The same holds at every local minimum relative to the fixed-support entropy fiber. A minimizing law may have more than two positive coordinates.

The [statement of Theorem 180](Fill15Paper.lean) on page 330 follows from a stronger local result. The [main theorems](Fill15Final.lean) are `Selection.gaussian15_local` and `Selection.gaussian15_global`. Neither assumes numerical bounds, analytic continuation or a prior structural classification of the optimizer. The proofs use kernel-checked numerical certificates.

| Question | Declaration and evidence |
| --- | --- |
| Can three distinct positive values tie for the minimum in dimension three? | [gaussian15_arc](Fill15Strict.lean) proves strict improvement by the better endpoint for every $0<h<\log 3$ and every interior angle. This includes $h=\log 2$. |
| What happened to the residual window $1.1\le\alpha\le1.25$? | [gaussian15_middle](Fill15Strict.lean) proves all three scalar cell values vanish. [gaussian15_triangle](Fill15Final.lean) proves strict positivity of the Hessian test on its specified triangle. |
| Which support sizes minimize? | [gaussian15_indices](Fill15Final.lean) retains **all ties** in a finite comparison. For $h>0$ the indices range from $\lceil e^h\rceil$ through $\min(n,\mathrm{band15Cap}(\alpha,h))$. |
| Which distributions attain the extrema? | [gaussian15_interiors and gaussian15_endpoints](Fill15Selection.lean) cover the entire feasible entropy interval. [gaussian15_unique and gaussian15_keys](Fill15Final.lean) give exactly one integer code per minimizing orbit under coordinate permutations. |
| What is left to evaluate? | [gaussian15_extrema](Fill15Selection.lean) gives a minimum over a finite set and an [integral formula](Fill15Top.lean) for the maximum. For $0<h<\log n$ there are [at most](Fill15Upper.lean) $2(\lceil e^h\rceil-1)$ upper multiplicity rows. A row can have several winning angles. |

**Scope.** These are mathematical criteria involving real comparisons and integration. No elementary evaluation algorithm, global uniqueness of the maximizer, or completion of the whole preprint is claimed.

### Reproduce this result

In a fresh checkout, use the pinned [Lean](lean-toolchain) and [mathlib](lakefile.toml) versions. With elan and Git installed, run

```sh
lake update
lake exe cache get
lake build Selection15 Paper15
lake env lean -DwarningAsError=true Selection15Audit.lean
lake env lean -DwarningAsError=true Paper15Audit.lean
```

[Mid15Closed](Mid15Closed.lean) supplies the analytic extension. [Tile15Complete](Tile15Complete.lean) combines the 115 rows, covering **20,539 sites at $t=1/16,1/4$** and **41,078 absolute errors bounded by** $10^{-16}$. These counts are separate from the 11,904 angular residuals. The [audit index](Selection15.tsv) covers the 225 named results in the 13 core modules of this release. [Four further results](Paper15.tsv) state the manuscript correspondence and the exact three-label comparison. Across these batches the only axiom dependencies are `propext`, `Classical.choice` and `Quot.sound`. Earlier batches have separate indices. The independent project-wide clean rebuild is in progress.

[中文进展与复核说明](FORMALIZATION.md) · [Proof entry points](Fill15Selection.lean) · [Manuscript correspondence](#manuscript-correspondence)

<details>
<summary>Earlier development notes, including intermediate hypotheses and partial grid counts</summary>

## An integer code for each minimizing orbit

[Fill15Keys](Fill15Keys.lean) decodes a positive index as a support size with either a uniform law or a single larger probability. Index zero is reserved for a single smaller probability at the first admissible support $B=\lceil e^h\rceil$. This extra index requires $B\ge 3$ and $h<\log B$. It can occur only if $B$ wins the endpoint comparison.

[Fill15Orbits](Fill15Orbits.lean) bounds the number of codes for $h>0$ by the number of integers from $B$ to $\min(n,\mathrm{band15Cap}(\alpha,h))$ inclusive, plus at most one extra index under the conditions above. [Fill15Canon](Fill15Canon.lean) proves the codes distinguish permutation orbits and gives a unique-code criterion under the two grid inputs.

[Rows 105–109](Tile15Part21.lean) bring the total to **19,909 sites**. Run `lake build OrbitCodes15` for nine modules and [200 declarations](OrbitCodes15.tsv).

## The complex continuation is proved

[Selection.mid15_analytic](Mid15Closed.lean) proves `Node12Analytic` without any additional hypotheses. On [Gauss15Zone](Gauss15Zone.lean), set $c=((\Im a)^2+(\Im b)^2+(\Im(b-a))^2)/6$. The proof gives

$$
|P(a,b)|>e^c P(\Re a,\Re b)/12,\quad |E(a,b)|+|E(b,a)|<320|P(a,b)|.
$$

The [integral identity](Lift15Identity.lean) continues the shifted Gaussian representation from the real line. A [common displacement](Lift15Good.lean) minimizes the sum of the three squared shifts. [Balancing the two real evaluations](Phase15Balance.lean) and using the [midpoint bound](Mid15Bounds.lean) gives the lower estimate. This discharges the edge hypothesis in the earlier progress notes below.

[Rows 100–104](Tile15Part20.lean) bring the grid to **19,254 sites**. [Fill15Table](Fill15Table.lean) gives the endpoint comparison rule, conditional here on the two inputs of [Node12Final](Node12Final.lean). Run `lake build Continuation15` to check 16 modules and [226 declarations](Continuation15.tsv).

## Two estimates for the remaining complex lower bound

[Gauss15Compare](Gauss15Compare.lean) proves that the sum of the two incident edge norms is at most 80/3 times the real three-label probability multiplied by exp(c), where c is the sum of the squared imaginary parts of a, b and b−a divided by six. Thus it suffices to prove that the complex probability has norm strictly greater than one twelfth of that scaled real probability.

[Shift15Hessian](Shift15Hessian.lean) proves the midpoint inequality for the real probability along **every** real line. [Phase15Base](Phase15Base.lean) proves a cosine bound and [Phase15Cdf](Phase15Cdf.lean) proves its preservation under integration against truncated Gaussian densities. Both arguments are independent of the node computations.

Through [rows 090–094](Tile15Part18.lean) and [095–099](Tile15Part19.lean), the cumulative count is **18,574 sites**. Run `lake build Midpoint15` for these 22 modules and their [420-declaration audit](Midpoint15.tsv).

## A single sufficient inequality for the complex extension

[Gauss15Pack](Gauss15Pack.lean) matches the actual Gaussian data on the real slice. [Gauss15Jets](Gauss15Jets.lean) verifies the cancellation conditions at the three ties assuming zero avoidance. The [complex edge bound](Gauss15Norm.lean) of 1 and [probability bound](Gauss15Mass.lean) of 2.8 hold throughout [the region](Gauss15Zone.lean).

Write P for `gauss15P` and E for `gauss15Edge`. [gauss15_analytic](Gauss15Close.lean) now proves the full analytic input under just this inequality on that region

\[
 |E(a,b)|+|E(b,a)| < 320\,|P(a,b)|.
\]

The inequality [Gauss15Ratio](Gauss15Ratio.lean) is a **hypothesis**. It implies zero avoidance and bounds the entries involving the reciprocal of P. The all-order two-value conclusion in the same file additionally needs the complete grid certificate.

[Rows 085–089](Tile15Part17.lean) bring the cumulative total to **17,139 sites**. Run `lake build Gaussian15` for 22 more modules and the [261-declaration audit](Gaussian15.tsv).

## Grid coverage through row 084

The [first](Tile15Part05.lean) and [last](Tile15Part16.lean) groups in this batch span rows 025–084. They add **11,010 sites**. Cumulative coverage is **16,384 of 20,539 sites**, or **32,768 real endpoint bounds**. Both orders use the same absolute error limit of 10⁻¹⁶. The last rows of the grid are shorter, so the site counts use [the actual index set](Node12Rows.lean). This batch leaves 4,155 sites outside the published proofs.

Run `lake build Rows15` for the 72 additional modules and their [2,244-declaration audit](Rows15.tsv). Earlier stages follow in reverse order.

## Which dimensions admit a given minimizing support?

Fix α > 1 and entropy h. [Class15All](Class15All.lean) defines a finite bound D independent of the ambient dimension. For each eligible support r ≤ D, let s be the first index in the same table with **strictly lower** cost than r. Use D + 1 if none exists. Then r occurs among the minimizing supports in dimension n exactly when

\[
r \le n \quad\text{and}\quad \min(n,D)<s.
\]

[band15_support and band15_law](Class15Stop.lean) cover all n ≥ 1, including ties. The interval is empty if s ≤ r and extends indefinitely if s = D + 1. This is a finite comparison rule with real inputs. [The cost for r = 3](List12Cost.lean) can require a continuous optimization.

[Gauss15Jet](Gauss15Jet.lean) proves the derivative formula for the complex three-label probability on affine lines. [Gauss15Branch](Gauss15Branch.lean) and [Gauss15Forms](Gauss15Forms.lean) construct the powers using a continuous logarithm along zero-free radial paths, and prove agreement with the positive real powers. Zero avoidance on the required domain and the quantitative estimates remain to be proved.

[Rows 020–024](Tile15Part04.lean) raise the cumulative count to 5,374 sites. Run `lake build Dimension15` to check these 17 modules and the [239-declaration audit](Dimension15.tsv).

## The low-order exclusion and the remaining interval

[Triad12Closed](Triad12Closed.lean) assembles all 30 scalar certificates. [Triad12WideClosed](Triad12WideClosed.lean) and [Class15Closed](Class15Closed.lean) exclude **three distinct positive masses** for a local minimum on a fixed support in any positive finite dimension when **1 < α ≤ 1.135**. This allows repeated masses. The proof is independent of the Hessian grid.

A remaining exception must have support size three and satisfy all the strict inequalities below, together with the Hessian obstruction in [class15_window](Class15Closed.lean).

* 1.135 < α < 2 − 4/(3√3) − 4.5 × 10⁻¹⁴
* Hα(4/5,1/5) < h < log 3 − 3.6 × 10⁻⁷

Outside this window, `class15_lower` gives all minimizing laws up to permutation, including ties. Inside it, [size15_classify](Class15Size.lean) describes the dimensions admitting a global minimum with three distinct positive masses. At fixed α and h they form the empty set, an interval from 3 through a finite index, or all dimensions from 3 onward. The [finite test](Class15Cut.lean) still uses the three-dimensional real-valued comparison. No assertion of existence of an exception is made.

[Rows 015–019](Tile15Part03.lean) bring the cumulative grid count to 4,300 sites. Run `lake build LowOrder15` for 43 modules and the [724-declaration audit](LowOrder15.tsv). The sections below record earlier stages.

## Removing the singularities at ties

[Ties15Triple](Ties15Triple.lean) and [Ties15Chart](Ties15Chart.lean) handle division by the three cubed linear factors, including their common zero. [Tube15Data](Tube15Data.lean) reduces the analytic input to regularity, identities at ties, agreement on the real slice and bounds on the entries. [Tube15Apply](Tube15Apply.lean) gives a sufficient second-moment test for the bounds with additional edge and mass estimates. Applying this reduction to the Gaussian functions still requires proofs of its hypotheses.

[Rows 010–014](Tile15Part02.lean) bring the cumulative total to **3,225 sites** with both endpoint bounds. The [low-order reduction](Class15Bridge.lean) at this stage takes the scalar certificate as a hypothesis. Run `lake build Extension15` for these 50 modules and their [335-declaration audit](Extension15.tsv).

## Finite-dimensional extrema and Hessian checks

For every finite dimension and order α > 1, [list12_raw_reversal](List12Raw.lean) characterizes the existence of a decrease in the support of a minimizing distribution. The two versions ask whether *some* pair of minimizers exhibits a decrease or *every* pair does at the same two entropy values. The criterion uses one integral test per intermediate support size. [list12_decision_iff](List12Decision.lean) and [list12_upper_all](List12Finite.lean) give optimizer tests up to permutation. They still involve real-valued comparisons and a continuous parameter.

The Hessian grid has **20,539 sites**. The first two groups ([000–004](Tile15Part00.lean), [005–009](Tile15Part01.lean)) certify **2,150 sites** with error at most 10⁻¹⁶ at each of two orders. [Ball12Cover](Ball12Cover.lean) proves the integer-to-real implication for any verified row. The [full interpolation result](Node12Final.lean) assumes the complete rounding certificate and the complex extension. The grid is separate from the angular certificate below.

Run `lake build Grid15` after setting up the pinned dependencies. [Declaration and axiom index](Grid15.tsv) · [中文说明](FORMALIZATION.md). This stage adds 149 source modules and 1,040 named declarations. Its audit uses at most `propext`, `Classical.choice` and `Quot.sound`. The independent clean build of the larger project is ongoing.

</details>

## Angular residuals verified in Lean

**All 11,904 residual checks passed.** The [joint theorem](Cert8Closed.lean) proves `Selection.cert8_closed : zoneCoeff31`. The [full residual bound](Cert8Residuals.lean) is available as `Selection.cert8_all_residuals : Cert8Tight`. It bounds the absolute error of every cosine fit at every angular node by $10^{-35}$. The [coefficient conclusion](ZoneIndices.lean) covers 31 × 8,193 normalized coefficients, each at least $10^{-18}$.

[Download the standalone Lean sources](cert8-replay.zip) · [Residual intervals (TSV)](Cert8Residuals.tsv) · [Axiom report](Cert8Audit.tsv) · [核验方法与形式化进度](FORMALIZATION.md)

The [application theorems](Cert8Application.lean) establish the grid tests throughout [−3, 3]. For a `PriceSolution` with α ≥ 1.23 and at least four positive coordinates, the positive probabilities take at most two distinct values. The low-order three-label case remains open in this formalization.

**384 列、每列 31 项均已通过，其中 58 列由辅助设备完成。** 合并定理已在主设备编译通过。原[分片任务](WORKER.md)已结束。逐项区间表供查阅，Lean 证明不依赖导出表。

## Manuscript correspondence

The Lean code is a verified subset of a larger research project. Of the 215 manuscript items, the table lists 27 whose statements are covered. Another 47 have checks for part of the argument or for special cases. The other 141 have no established full correspondence. These counts include results obtained from stronger statements. They do not certify every derivation in the preprint. The source files give the exact domains, hypotheses, normalizations and conclusions. The correspondence to the manuscript was checked manually.

| Item | Scope | Lean declaration |
| --- | --- | --- |
| 4 | Slope and exponent bounds | [Selection.lemma4](SpotExponents.lean) |
| 7 | Merging two coordinates for independent identically distributed positive variables | [MergeLaw.lemma7_upper and MergeLaw.lemma7_lower](MergeLawIID.lean) |
| 8 | Binary test | [BinaryTest.lemma8](BinaryTest.lean) |
| 9 | Sign of the third central moment | [Selection.lemma9](SkewSign.lean) |
| 10 | Normal ratios | [Selection.lemma10](NormalRatios.lean) |
| 19 | Bounds on exceptional laws, uniqueness at high entropy, and stabilization up to zero coordinates | [Rank limits](Rank8Global.lean), [large-entropy minimum](Rank8Min.lean), [maximizer](Rank8Max.lean) and [stabilization](Rank8Stable.lean) |
| 21 | At most three positive levels at fixed-face stationary points and multiplicities at local extrema for every order above one | [Selection.theorem21](Full10Closed.lean) |
| 35 | Lower profile, support and largest atom, exceptional entropy | [finite and infinite scales](Run18FloorProfiles.lean) · [threshold](Run18FloorStar.lean) |
| 36 | Largest exceptional support and uniform realization at the prescribed levels | [limits](Run18RareResult.lean) · [uniform estimate](Run18RareUniform.lean) |
| 37 | Uniform support law, shape of the support curve and limiting minimum | [uniform](Run18LawUniform.lean) · [curve](Run18LawProfile.lean) · [minimum](Run18CrestResult.lean) |
| 38 | Largest support reversal, prescribed levels and least dimension for a fixed exponent | [maximum](Run18DropUniform.lean) · [first dimension](Run18DropResult.lean) |
| 44 | Exclusion at large gaps, via the stronger result for all positive gaps | [Selection.lemmas44_45_51_113](Paper17Faces.lean) |
| 45 | Compact gap exclusion by the same fixed-face argument | [Selection.lemmas44_45_51_113](Paper17Faces.lean) |
| 51 | Fixed-face exclusion for all positive middle multiplicities | [Selection.lemmas44_45_51_113](Paper17Faces.lean) |
| 71 | Endpoint families for sorted minimizing laws in every finite dimension, including both original uniform-threshold statements | [Selection.theorem71_uniform and paper16_local](Paper16Ends.lean) |
| 113 | Three active offset blocks with arbitrary positive gaps and middle multiplicity | [Selection.lemmas44_45_51_113](Paper17Faces.lean) |
| 140 | Largest third moment for monotone Gaussian contractions at fixed variance | [Selection.lemma140](Clip10All.lean) |
| 170 | At most two positive levels at global minima, and no three-level fixed-face local minima | [Selection.theorem170](Paper17Faces.lean) |
| 180 | No three positive levels at a local minimum on its positive face for 0 < α−1 ≤ 1/4, and at most two positive levels at every global minimum for α > 1 | [Selection.theorem180](Fill15Paper.lean) |
| 194 | Strict weighted four-offset comparison at β ≥ 0.23 | [Selection.lemma194](Bound11Closed.lean) |
| 195 | Monotonicity and limiting values of an envelope | [Selection.lemma195](TiltHull.lean) |
| 196 | Triple-mean comparison, secants with ties, and the two-level property at α ≥ 1.25 | [Selection.lemma196](Quarter11Final.lean) |
| 197 | Curvature on the offset hull | [Selection.lemma197](FisherHull.lean) |
| 198 | Stationarity contradicts the single diagonal test for three ordered positive labels | [exclusion](Diagonal17Conclusion.lean) · [numerical replay](make_diagonal17.py) |
| 209 | Strict differential inequality on normalized rays for mean score at most five | [Selection.theorem209](Full10Closed.lean) |
| 211 | Grouping, the sharp Shannon constant with all equality cases, and the single-group bound | [Grouping](Run18MixAppend.lean), [sharp bound](Run18MixSharp.lean), [one group](Run18BinarySingle.lean) |
| 215 | Strict convexity and a four-zero bound for normal ratios | [Selection.lemma215](Wr9Finish.lean) |

For item 19 take a positive entropy level for the full-support maximum. At entropy zero all feasible laws are point masses. The exceptional cases in [Rank8Global](Rank8Global.lean) are expressed by excluding the endpoint patterns. The rank threshold uses [the expectation formula](Rank8Expectation.lean) and [the integer maximum](Rank8Index.lean). The stabilization result matches every minimizing law across dimensions by a bijection of the positive coordinates.

For item 21, [stationarity](Full10Stationary.lean) uses two-sided differentiable feasible paths in the positive face. The [multiplicity statements](Full10Levels.lean) concern distinct positive probabilities. A three-level local maximum has a single middle entry. A three-level local minimum has a single entry at each extreme, and a two-level local minimum has at least one singleton. The full-order proof uses kernel-checked interval arithmetic. For 1 < α ≤ 36/35, [a separate argument](Full10Direct.lean) avoids the 161 cutoff integrals. It does not formalize a separate purely analytic derivation over the entire low-order interval in the manuscript.

For item 180 (p. 330), the local theorem holds for every order above one, without a stationarity assumption. It implies the statement on stationary points in the manuscript. Theorem 198 (p. 352) asks for a contradiction under stationarity and the diagonal condition alone. The [two endpoint bounds](Diagonal17Conclusion.lean) now close the [diagonal reduction](D16Window.lean).

For item 209, take the density proportional to ω(t) Φ(t − x) on a right ray or on the real line, with x ≥ 0 and ω = φ/Φ. Write m = E(t + ω), Q = E(ω″/ω), R = E(−ω‴/ω). If m ≤ 5, the conclusion is R + mQ − 2Q²/m < 0. The [finite comparison](Arc10Grid.lean) uses sixteen intervals. The [quadrature bound](Quad10Rule.lean) includes truncation and integration error. The 161 integral signs are checked in 2,576 panels, with 64 nodes each. [The final assembly](Quad10Closed.lean) uses all 40 groups and the initial integral. No external numeric oracle is assumed.

For item 140, take a standard normal Z. Among centered nondecreasing 1-Lipschitz functions of Z of a given variance in (0,1), the centered positive part of Z − a attains the largest third moment. The cutoff a is unique for that variance. For a ≥ 0 the bound holds with a variance upper bound as well. [The comparison](Clip10Compare.lean) includes the case without a finite crossing.

For item 215, let ω be the standard normal density divided by its distribution function. Write u = t + ω(t), q(u) = ω″(t)/ω(t) and r(u) = −ω‴(t)/ω(t). On u > 0 we prove q″ > 0 and at most four distinct zeros of r(u) + a + b u + c q(u) for any real coefficients. The auxiliary [three-zero bound](Tail9Three.lean) assumes c ≤ 0. It concerns this scalar function alone.

## Additional verified results with restricted scope

A related [first-variation lemma](Pg9Variation.lean) uses a probability density ω(t) Φ(t − x) p(t), where x ≥ 0 and p is bounded, nonnegative and nondecreasing. The functions and moments are specified in [Osc9Localization](Osc9Localization.lean) and [Osc9Center](Osc9Center.lean). For the centered variation F the theorem **assumes** all hinge integrals are nonnegative. It proves strict positivity at interior support points. If the integral of F times log Φ(t − x) vanishes, it also proves that the integral of F times ω(t − x) is strictly negative. This lemma does not prove that an extremizing density satisfies the variation assumptions.

For m ≤ 5, [Act9Power](Act9Power.lean) proves a truncated-power form almost everywhere under the comparison hypothesis [Mix9Win](Mix9Win.lean). The proof derives the hinge condition from optimality for the specified changes of density. The [boundary argument](Act9NoMix.lean) combines forward and reverse variations. The [compactness and attainment theorem](Cap10Compact.lean) and [maximizer theorem](Cap10Max.lean) establish existence and discharge the comparison hypothesis for the stated class. The independent whole-line [selection lemma](Cap10Helly.lean) uses classical Helly selection. See also the related interval result in [Numlib](https://github.com/bridgekat/numlib-auto/blob/4944381f913e613451780244b4be0dd210712556/Numlib/Analysis/Sobolev/Interval/Embedding.lean).

For the precise class see [Cap10Law](Cap10Core.lean). The logarithm of the weight is concave as a function of log Φ(t − x) on the interior where it is finite. A [simultaneous change in offset and weight](Slide10Exclude.lean) rules out all exponents greater than one in the density at a global maximum. The [reduction](Slide10Reduction.lean) proves that strict negativity on normalized rays with exponent one is equivalent to a uniform negative bound for the full class. In particular [the uniform inequality](Full10Closed.lean) applies to the entire [power family](Whole10Powers.lean) with density proportional to ω(t) Φ(t − x)ᵏ on any upper ray or the whole line, all real k ≥ 1, x ≥ 0 and m ≤ 5.

## Sharp threshold and finite-dimensional extrema

Write β = α − 1 > 0 and use natural logarithms. P has the smallest feasible support and all but at most one of its positive masses are equal maxima. Q has full support at positive entropy and all but at most one mass are equal minima. Uniqueness here is up to permutation.

[Selection.gaussian_bound11_threshold](Bound11Closed.lean) proves that P minimizes at all feasible levels in all dimensions exactly for α ≥ 2 − 4/(3√3). The same threshold characterizes Q maximizing at all positive entropy levels in all dimensions. [Below the threshold](Bound11Failure.lean) both assertions fail in dimension three in an explicit interval just below log 3. [The integral proof](Step11Closed.lean) checks all 53 groups for the sharp three-label test. The compact margin is bounded below by x²/10¹⁶, with equality at zero. [The four-label comparison](Slide11Closed.lean) uses 189 intervals and [the triple-mean comparison](Quarter11Closed.lean) uses 14. These proofs do not assume the separate angular grid.

A [standalone source archive](sharp10-replay.zip) includes the original calculation in `Sharp10Closed.lean` and all 53 additional groups. It checks the same integrals as `Step11Closed.lean` using a different grouping. The two versions define several of the same names. Unpack the archive in a separate empty directory and follow its README. The SHA-256 digest is `7026a5f190d09ba8bf1fd3b3023dd3257e42567d73f3b289ec995d0cda5794bd`.

[原积分证书的独立复核包](sharp10-replay.zip)包含全部项目源码和最终五项声明的公理报告。请在单独的空目录中解压，勿与主项目混合导入。两条路径覆盖同一批积分，不能重复计数。

[The orbit tests](Orbit11Quadrature.lean) characterize all optimizers by multiplicities and integrals at every finite dimension and order α > 1. These are exact criteria. They do not bound the cost of evaluating the integrals or deciding equality of real values. [Additional uniqueness results](Bound11Final.lean) hold for α ≥ 1.23 outside the three-label transition.

[At a fixed-face local minimum](Inter11Class.lean) with 1 < α ≤ 1.25, three distinct positive masses require exactly three positive entries. The proof excludes the [interior curvature failure](Inter11End.lean). Every putative three-level local minimum must have 1 + 1/14 < α < 2 − 4/(3√3) − 4.5 × 10⁻¹⁴. [The earlier test](Triad11Closed.lean) is a sufficient system of four strict inequalities for a one-variable integral with two price gaps. [The scalar domain](Focus11Box.lean) requires their sum to lie in (0.006, 4), the smallest mass to exceed 0.001 and the middle to smallest log ratio to be below 6. [The global two-level question](Sweep11Closed.lean) is equivalent to vanishing of a specified sum of three nonnegative integrals. The integral equality is now [proved](Fill15Strict.lean) via the Hessian obstruction. No independent proof of the entire four-inequality system is claimed here.

[The minimum recursion](List11Closed.lean) propagates all winning support sizes, including ties, by comparing one new candidate each time the dimension increases from n ≥ 3 at fixed 0 < h ≤ log n. The new [three-label strict inequality](Fill15Strict.lean) eliminates the extra candidate even in the starting three-dimensional case. [An explicit stopping bound](Stable11Closed.lean) holds uniformly for α ≥ a > 1 and 0 < e ≤ h ≤ log k. The [auxiliary margin](Bound11Ray.lean) is negative on the ray x ≤ −8, so its compact sign test cannot be extended to the whole real line.

## Proof and audit scope

The proof of the zero bound differentiates along the Gaussian curve, eliminates the leading terms in three polynomial identities, and checks the resulting univariate signs with exact integer arithmetic in the kernel. See [the propagation argument](Cross9Step.lean), [the sign certificates](Wr9Mark.lean), and [Rolle’s theorem applied to the ratios](Wr9Zeros.lean). The general Wronskian framework is classical. See also [Novaes and Torregrosa](https://www.sciencedirect.com/science/article/pii/S0022247X16306813).

The default `Audit` target covers 1,651 proof modules with 26,106 named theorem and lemma declarations. The optional `Angular` target adds 349 modules and reuses 376 modules from the default target. Many are intermediate implications. When a helper assumes a bound, its proof establishes the implication only. The separate `Selection15` target proves the all-order two-value theorem for minima. The entire collection of dimension-dependent asymptotic claims still needs separate verification. No claim of priority is made.

## Reproduce

Use the [Lean toolchain](lean-toolchain) and the mathlib revision in [lakefile.toml](lakefile.toml). With elan and Git installed, start in a fresh clone.

```sh
lake update
lake exe cache get
lake build
lake env lean -DwarningAsError=true AxiomAudit.lean
```

[AxiomAudit.lean](AxiomAudit.lean) imports the default subset and prints the axiom dependencies of every named result in that subset. A local audit of every declaration in disjoint batches on a clean project build found only *propext*, *Classical.choice* and *Quot.sound* across these declarations. No external quadrature computations are needed to check this subset.

### Optional angular calculation

From the same checkout, after fetching the pinned dependencies, run the following commands. These checks can take many hours. The default build target is unchanged.

```sh
lake build Angular
lake env lean -DwarningAsError=true Cert8Closed.lean
lake env lean -DwarningAsError=true Cert8Residuals.lean
lake env lean -DwarningAsError=true Cert8Application.lean
```

The [standalone archive](cert8-replay.zip) contains the 724 source modules for the joint theorem and its two applications, with build instructions and a checksum manifest. Unpack it into a separate empty directory. Its SHA-256 is `7e604705d47d4f9fd7550c5c66d6ac9cf84f6560efef4351f107de2aa18dfc5a`. The repository also includes the direct residual statement in `Cert8Residuals.lean`.

The completed run used staged builds on two Windows x64 machines. The primary machine regenerated the 58 returned sources, replayed their integer checks, compared the toolchain and file digests, checked the types and axiom dependencies of the imported declarations, and compiled the joint theorem. Compiled files are excluded. The full clean rebuild is still in progress.

The [optional Python exporter](export_cert8.py) replays the interval arithmetic and checks the TSV byte for byte. In each row, multiply the two integer endpoints by $10^{-100}$ to recover the interval for the grid value minus its cosine fit. The table itself is an external export. Use the Lean declarations for the formal bounds.
