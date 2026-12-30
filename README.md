# Gaussian selection and Rényi entropy in Lean

This is a verified subset of a larger research project. It covers seven lemmas and one theorem, listed below by their working manuscript numbers. The source files give the exact domains, hypotheses, normalizations and conclusions. The correspondence to the manuscript was checked manually.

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

For item 19 take a positive entropy level for the full-support maximum. At entropy zero all feasible laws are point masses. The exceptional cases in [Rank8Global](Rank8Global.lean) are expressed by excluding the endpoint patterns. The rank threshold uses [the expectation formula](Rank8Expectation.lean) and [the integer maximum](Rank8Index.lean). The stabilization result matches every minimizing law across dimensions by a bijection of the positive coordinates.

The import closure contains 304 proof modules with 1496 named theorem and lemma declarations. Many are intermediate implications. When a helper assumes a bound, its proof establishes the implication only. The full finite-dimensional classification, the sharp transition, the unrestricted three-level and two-level results, and the full set of integral certificates are outside the claims of this release. No claim of priority is made.

## Reproduce

Use the [Lean toolchain](lean-toolchain) and the mathlib revision in [lakefile.toml](lakefile.toml). With elan and Git installed, start in a fresh clone.

```sh
lake update
lake exe cache get
lake build
lake env lean -DwarningAsError=true AxiomAudit.lean
```

[AxiomAudit.lean](AxiomAudit.lean) imports the entire subset and prints the axiom dependencies of every named result. The local audit found only *propext*, *Classical.choice* and *Quot.sound* across these declarations. No external quadrature computations are needed to check this subset.
