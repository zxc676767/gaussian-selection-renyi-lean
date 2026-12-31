# Gaussian selection and Rényi entropy in Lean

> **Research preprint · Partial Lean formalization**  
> [Read the 416-page manuscript](PowerBounds.pdf) · [Scope and limitations](PREPRINT.md)  
> Only selected results have been verified. The full text has not undergone peer review.  
> **研究预印本，尚未完全形式化。** 下表列出已逐项对照的结果。全文仍需独立审查。

[Windows x64 助算说明与分片包](WORKER.md) · [Source kit for one additional worker](cert8-worker.zip)

The Lean code is a verified subset of a larger research project. The table lists nine lemmas and three theorems by their working manuscript numbers. Further restricted results are described below. The source files give the exact domains, hypotheses, normalizations and conclusions. The correspondence to the manuscript was checked manually.

| Item | Scope | Lean declaration |
| --- | --- | --- |
| 4 | Slope and exponent bounds | [Selection.lemma4](SpotExponents.lean) |
| 7 | Merging two coordinates for independent identically distributed positive variables | [MergeLaw.lemma7_upper and MergeLaw.lemma7_lower](MergeLawIID.lean) |
| 8 | Binary test | [BinaryTest.lemma8](BinaryTest.lean) |
| 9 | Sign of the third central moment | [Selection.lemma9](SkewSign.lean) |
| 10 | Normal ratios | [Selection.lemma10](NormalRatios.lean) |
| 19 | Bounds on exceptional laws, uniqueness at high entropy, and stabilization up to zero coordinates | [Rank limits](Rank8Global.lean), [large-entropy minimum](Rank8Min.lean), [maximizer](Rank8Max.lean) and [stabilization](Rank8Stable.lean) |
| 21 | At most three positive levels at fixed-face stationary points and multiplicities at local extrema for every order above one | [Selection.theorem21](Full10Closed.lean) |
| 140 | Largest third moment for monotone Gaussian contractions at fixed variance | [Selection.lemma140](Clip10All.lean) |
| 195 | Monotonicity and limiting values of an envelope | [Selection.lemma195](TiltHull.lean) |
| 197 | Curvature on the offset hull | [Selection.lemma197](FisherHull.lean) |
| 209 | Strict differential inequality on normalized rays for mean score at most five | [Selection.theorem209](Full10Closed.lean) |
| 215 | Strict convexity and a four-zero bound for normal ratios | [Selection.lemma215](Wr9Finish.lean) |

For item 19 take a positive entropy level for the full-support maximum. At entropy zero all feasible laws are point masses. The exceptional cases in [Rank8Global](Rank8Global.lean) are expressed by excluding the endpoint patterns. The rank threshold uses [the expectation formula](Rank8Expectation.lean) and [the integer maximum](Rank8Index.lean). The stabilization result matches every minimizing law across dimensions by a bijection of the positive coordinates.

For item 21, [stationarity](Full10Stationary.lean) uses two-sided differentiable feasible paths in the positive face. The [multiplicity statements](Full10Levels.lean) concern distinct positive probabilities. A three-level local maximum has a single middle entry. A three-level local minimum has a single entry at each extreme, and a two-level local minimum has at least one singleton. The full-order proof uses kernel-checked interval arithmetic. For 1 < α ≤ 36/35, [a separate argument](Full10Direct.lean) avoids the 161 cutoff integrals. It does not formalize a separate purely analytic derivation over the entire low-order interval in the manuscript.

For item 209, take the density proportional to ω(t) Φ(t − x) on a right ray or on the real line, with x ≥ 0 and ω = φ/Φ. Write m = E(t + ω), Q = E(ω″/ω), R = E(−ω‴/ω). If m ≤ 5, the conclusion is R + mQ − 2Q²/m < 0. The [finite comparison](Arc10Grid.lean) uses sixteen intervals. The [quadrature bound](Quad10Rule.lean) includes truncation and integration error. The 161 integral signs are checked in 2,576 panels, with 64 nodes each. [The final assembly](Quad10Closed.lean) uses all 40 groups and the initial integral. No external numeric oracle is assumed.

For item 140, take a standard normal Z. Among centered nondecreasing 1-Lipschitz functions of Z of a given variance in (0,1), the centered positive part of Z − a attains the largest third moment. The cutoff a is unique for that variance. For a ≥ 0 the bound holds with a variance upper bound as well. [The comparison](Clip10Compare.lean) includes the case without a finite crossing.

For item 215, let ω be the standard normal density divided by its distribution function. Write u = t + ω(t), q(u) = ω″(t)/ω(t) and r(u) = −ω‴(t)/ω(t). On u > 0 we prove q″ > 0 and at most four distinct zeros of r(u) + a + b u + c q(u) for any real coefficients. The auxiliary [three-zero bound](Tail9Three.lean) assumes c ≤ 0. It concerns this scalar function alone.

## Additional verified results with restricted scope

A related [first-variation lemma](Pg9Variation.lean) uses a probability density ω(t) Φ(t − x) p(t), where x ≥ 0 and p is bounded, nonnegative and nondecreasing. The functions and moments are specified in [Osc9Localization](Osc9Localization.lean) and [Osc9Center](Osc9Center.lean). For the centered variation F the theorem **assumes** all hinge integrals are nonnegative. It proves strict positivity at interior support points. If the integral of F times log Φ(t − x) vanishes, it also proves that the integral of F times ω(t − x) is strictly negative. This lemma does not prove that an extremizing density satisfies the variation assumptions.

For m ≤ 5, [Act9Power](Act9Power.lean) proves a truncated-power form almost everywhere under the comparison hypothesis [Mix9Win](Mix9Win.lean). The proof derives the hinge condition from optimality for the specified changes of density. The [boundary argument](Act9NoMix.lean) combines forward and reverse variations. The [compactness and attainment theorem](Cap10Compact.lean) and [maximizer theorem](Cap10Max.lean) establish existence and discharge the comparison hypothesis for the stated class. The independent whole-line [selection lemma](Cap10Helly.lean) uses classical Helly selection. See also the related interval result in [Numlib](https://github.com/bridgekat/numlib-auto/blob/4944381f913e613451780244b4be0dd210712556/Numlib/Analysis/Sobolev/Interval/Embedding.lean).

For the precise class see [Cap10Law](Cap10Core.lean). The logarithm of the weight is concave as a function of log Φ(t − x) on the interior where it is finite. A [simultaneous change in offset and weight](Slide10Exclude.lean) rules out all exponents greater than one in the density at a global maximum. The [reduction](Slide10Reduction.lean) proves that strict negativity on normalized rays with exponent one is equivalent to a uniform negative bound for the full class. In particular [the uniform inequality](Full10Closed.lean) applies to the entire [power family](Whole10Powers.lean) with density proportional to ω(t) Φ(t − x)ᵏ on any upper ray or the whole line, all real k ≥ 1, x ≥ 0 and m ≤ 5.

Let β = α − 1. At a fixed-face local minimum there are at most two distinct positive masses when β ≤ 1/70, when α ≥ 24/17, or when the entropy h ≥ 53.5 in natural units. The [order-dependent bound](Curve10RefWindow.lean) is stronger and includes all global ties above its closed entropy threshold. For β ≥ 1/37 and h ≥ 53.5 the [minimizing orbit](Curve10RefExact.lean) is unique and its support has size ⌈exp h⌉. For 1.1 ≤ α ≤ 1.25, a [three-level local minimum](Curve10FinalRegion.lean) would require exactly three positive entries and entropy strictly between the [binary entropy with odds exp(2)](Binary10Ratio.lean) and log 3. In both complementary closed entropy ranges, [the orbit test](Full10Closed.lean) includes ties. The all-order two-level claim remains open in this formalization.

The [three-label local secant test](Sharp9Lower.lean) holds exactly at orders α ≥ 2 − 4/(3√3) among α > 1. This statement concerns a neighborhood of equal offsets with positive span. Two offsets may coincide. The [explicit radius](Sharp10Radius.lean) is 1/200. [Further global implications](Sharp10Join.lean) require Sharp10Matched, a list of 53 block equalities. The 209 integer comparisons with candidate inputs have been checked. This snapshot leaves the equalities to the actual quadrature sums as explicit hypotheses. It does not assert the global secant comparison unconditionally.

## Proof and audit scope

The proof of the zero bound differentiates along the Gaussian curve, eliminates the leading terms in three polynomial identities, and checks the resulting univariate signs with exact integer arithmetic in the kernel. See [the propagation argument](Cross9Step.lean), [the sign certificates](Wr9Mark.lean), and [Rolle’s theorem applied to the ratios](Wr9Zeros.lean). The general Wronskian framework is classical. See also [Novaes and Torregrosa](https://www.sciencedirect.com/science/article/pii/S0022247X16306813).

The import closure contains 989 proof modules with 7288 named theorem and lemma declarations. Many are intermediate implications. When a helper assumes a bound, its proof establishes the implication only. The full finite-dimensional classification, the sharp transition, the unrestricted two-level result, and the full set of integral certificates are outside the claims of this release. No claim of priority is made.

## Reproduce

Use the [Lean toolchain](lean-toolchain) and the mathlib revision in [lakefile.toml](lakefile.toml). With elan and Git installed, start in a fresh clone.

```sh
lake update
lake exe cache get
lake build
lake env lean -DwarningAsError=true AxiomAudit.lean
```

[AxiomAudit.lean](AxiomAudit.lean) imports the entire subset and prints the axiom dependencies of every named result. A local audit of every declaration in disjoint batches on a clean project build found only *propext*, *Classical.choice* and *Quot.sound* across these declarations. No external quadrature computations are needed to check this subset.
