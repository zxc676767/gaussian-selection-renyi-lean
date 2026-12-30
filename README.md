# Gaussian selection and Rényi entropy in Lean

This is a verified subset of a larger research project. The table lists eight lemmas and one theorem by their working manuscript numbers. Further restricted results are described below. The source files give the exact domains, hypotheses, normalizations and conclusions. The correspondence to the manuscript was checked manually.

| Item | Scope | Lean declaration |
| --- | --- | --- |
| 4 | Slope and exponent bounds | [Selection.lemma4](SpotExponents.lean) |
| 7 | Merging two coordinates for independent identically distributed positive variables | [MergeLaw.lemma7_upper and MergeLaw.lemma7_lower](MergeLawIID.lean) |
| 8 | Binary test | [BinaryTest.lemma8](BinaryTest.lean) |
| 9 | Sign of the third central moment | [Selection.lemma9](SkewSign.lean) |
| 10 | Normal ratios | [Selection.lemma10](NormalRatios.lean) |
| 19 | Bounds on exceptional laws, uniqueness at high entropy, and stabilization up to zero coordinates | [Rank limits](Rank8Global.lean), [large-entropy minimum](Rank8Min.lean), [maximizer](Rank8Max.lean) and [stabilization](Rank8Stable.lean) |
| 195 | Monotonicity and limiting values of an envelope | [Selection.lemma195](TiltHull.lean) |
| 197 | Curvature on the offset hull | [Selection.lemma197](FisherHull.lean) |
| 215 | Strict convexity and a four-zero bound for normal ratios | [Selection.lemma215](Wr9Finish.lean) |

For item 19 take a positive entropy level for the full-support maximum. At entropy zero all feasible laws are point masses. The exceptional cases in [Rank8Global](Rank8Global.lean) are expressed by excluding the endpoint patterns. The rank threshold uses [the expectation formula](Rank8Expectation.lean) and [the integer maximum](Rank8Index.lean). The stabilization result matches every minimizing law across dimensions by a bijection of the positive coordinates.

For item 215, let ω be the standard normal density divided by its distribution function. Write u = t + ω(t), q(u) = ω″(t)/ω(t) and r(u) = −ω‴(t)/ω(t). On u > 0 we prove q″ > 0 and at most four distinct zeros of r(u) + a + b u + c q(u) for any real coefficients. The auxiliary [three-zero bound](Tail9Three.lean) assumes c ≤ 0. It concerns this scalar function alone.

## Additional verified results with restricted scope

A related [first-variation lemma](Pg9Variation.lean) uses a probability density ω(t) Φ(t − x) p(t), where x ≥ 0 and p is bounded, nonnegative and nondecreasing. The functions and moments are specified in [Osc9Localization](Osc9Localization.lean) and [Osc9Center](Osc9Center.lean). For the centered variation F the theorem **assumes** all hinge integrals are nonnegative. It proves strict positivity at interior support points. If the integral of F times log Φ(t − x) vanishes, it also proves that the integral of F times ω(t − x) is strictly negative. This lemma does not prove that an extremizing density satisfies the variation assumptions.

For m ≤ 5, [Act9Power](Act9Power.lean) proves a truncated-power form almost everywhere under the comparison hypothesis [Mix9Win](Mix9Win.lean). The proof derives the hinge condition from optimality for the specified changes of density. The [boundary argument](Act9NoMix.lean) combines forward and reverse variations. Existence of a maximizing density and the final inequality on the reduced family remain open in this formalization.

For orders α > 1, write β = α − 1. For either global extremum the [three-level bound](Short9Axis.lean) holds if β ≤ 1/37 or βh ≥ 10.3α. At a global minimum there are [at most two distinct positive masses](Curve9All.lean) if β ≤ 1/250. See [Curve9Orbits](Curve9Orbits.lean) for the candidate comparison including ties and for the separate sufficient condition h ≥ 380 with natural logarithms.

The [three-label local secant test](Sharp9Lower.lean) holds exactly at orders α ≥ 2 − 4/(3√3) among α > 1. This statement concerns a neighborhood of equal offsets with positive span. Two offsets may coincide. The global secant comparison is still open in this formalization.

## Proof and audit scope

The proof of the zero bound differentiates along the Gaussian curve, eliminates the leading terms in three polynomial identities, and checks the resulting univariate signs with exact integer arithmetic in the kernel. See [the propagation argument](Cross9Step.lean), [the sign certificates](Wr9Mark.lean), and [Rolle’s theorem applied to the ratios](Wr9Zeros.lean). The general Wronskian framework is classical. See also [Novaes and Torregrosa](https://www.sciencedirect.com/science/article/pii/S0022247X16306813).

The import closure contains 691 proof modules with 3061 named theorem and lemma declarations. Many are intermediate implications. When a helper assumes a bound, its proof establishes the implication only. The full finite-dimensional classification, the sharp transition, the unrestricted three-level and two-level results, and the full set of integral certificates are outside the claims of this release. No claim of priority is made.

## Reproduce

Use the [Lean toolchain](lean-toolchain) and the mathlib revision in [lakefile.toml](lakefile.toml). With elan and Git installed, start in a fresh clone.

```sh
lake update
lake exe cache get
lake build
lake env lean -DwarningAsError=true AxiomAudit.lean
```

[AxiomAudit.lean](AxiomAudit.lean) imports the entire subset and prints the axiom dependencies of every named result. A local audit of every declaration in disjoint batches on a clean project build found only *propext*, *Classical.choice* and *Quot.sound* across these declarations. No external quadrature computations are needed to check this subset.
