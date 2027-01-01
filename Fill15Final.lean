import Mid15Closed
import Fill15Canon
import Class15Size
import Tile15Complete

/-! Endpoint selection in any nonzero finite dimension. The analytic
continuation and all numerical bounds are supplied by imported proofs. -/
noncomputable section
open Set Real
namespace Selection

theorem gaussian15_triangle {x y t : ℝ} (hx : x ∈ Ioc (0:ℝ) (23/12))
    (hy : y ∈ Ioc (0:ℝ) 4) (hs : x + y < 4) (ht : t ∈ Icc (1/16:ℝ) (1/4)) :
    0 < hess12Test x y t :=
  node12_triangle mid15_analytic tile15_complete hx hy hs ht

variable {n r : ℕ} [NeZero n] {α h : ℝ} {p : Fin n → ℝ}

/-- Two distinct positive mass values suffice even at a local minimum
relative to the fixed-support entropy fiber. -/
theorem gaussian15_local (ha : 1 < α) (hp : Law p) (he : entropy α p = h)
    (hm : IsLocalMinOn gaussianWidth (full10Face α h p) p) :
    (positiveMasses p).card ≤ 2 :=
  node12_minimum mid15_analytic tile15_complete ha hp he hm

theorem gaussian15_global (ha : 1 < α) (hp : Law p) (he : entropy α p = h)
    (hm : IsMinOn gaussianWidth {q | Law q ∧ entropy α q = h} p) :
    (positiveMasses p).card ≤ 2 :=
  node12_global mid15_analytic tile15_complete ha hp he hm

theorem gaussian15_no_exception (ha : 1 < α) : ¬ Orbit11Exception n α h := by
  rintro ⟨p,ho,h3⟩
  exact h3.not_le (gaussian15_global ha ho.1 ho.2.1 ho.2.2)

theorem gaussian15_no_third (ha : 1 < α) : ¬ List12Third α h :=
  fun ht => gaussian15_no_exception ha (fill15_three ha ht)

theorem gaussian15_last (ha : 1 < α) : size15Last α h = 0 :=
  (size15_last α h).resolve_right fun t => gaussian15_no_third ha t.2.2.1

theorem gaussian15_cost (ha : 1 < α) :
    list12Cost α h = list12Endpoints α h :=
  fill15_cost (node12_pure mid15_analytic tile15_complete ha) ha

theorem gaussian15_value (ha : 1 < α) (hh : h ∈ Icc 0 (log n)) :
    IsLeast (↑(list12Values n α h) : Set ℝ) (orbit11Answer false n α h) :=
  node12_value mid15_analytic tile15_complete ha hh

theorem gaussian15_law (ha : 1 < α) (hp : Law p) (he : entropy α p = h) :
    IsMinOn gaussianWidth {q | Law q ∧ entropy α q = h} p ↔
      Fill15Win n α h (positiveSupport p).card ∧
      gaussianWidth p = list12Endpoints α h (positiveSupport p).card := by
  rw [fill15_law (node12_pure mid15_analytic tile15_complete ha) ha hp he]
  exact and_assoc.symm

theorem gaussian15_support (ha : 1 < α) :
    (∃ p : Fin n → ℝ, Orbit11Opt false α h p ∧ (positiveSupport p).card = r) ↔
      Fill15Win n α h r :=
  fill15_support mid15_analytic tile15_complete ha

theorem gaussian15_indices (ha : 1 < α)
    (hh : 0 < h) :
    r ∈ Orbit11Supports false n α h ↔
      let d := min n (band15Cap α h)
      ⌈exp h⌉₊ ≤ r ∧ r ≤ d ∧
        ∀ s : ℕ, ⌈exp h⌉₊ ≤ s → s ≤ d → list12Endpoints α h r ≤ list12Endpoints α h s :=
  fill15_indices mid15_analytic tile15_complete ha hh

theorem gaussian15_distribution (ha : 1 < α) :
    Orbit11Opt false α h p ↔
      ∃ k m, ∃ S : Orbit11Strip false n k 0 m h,
        Fill15Win n α h (k+0+m) ∧
        orbit11Track k 0 m α h (1/2) = list12Endpoints α h (k+0+m) ∧
        ∃ σ : Equiv.Perm (Fin n), p = orbit11Point α h (1/2) S.1 ∘ σ :=
  fill15_distribution mid15_analytic tile15_complete ha

theorem gaussian15_dimension (ha : 1 < α)
    (hh : h ∈ Icc 0 (log n)) :
    ∃ r, Fill15Win n α h r ∧ ∀ p : Fin n → ℝ, Law p → entropy α p = h →
      ((IsMinOn gaussianWidth {q | Law q ∧ entropy α q = h} p ↔
        gaussianWidth p = list12Endpoints α h r) ∧
       (IsMaxOn gaussianWidth {q | Law q ∧ entropy α q = h} p ↔
        gaussianWidth p = list12UpperValue n α h)) :=
  fill15_dimension mid15_analytic tile15_complete ha hh

/-- Exactly one code per orbit of minimizing laws. The permutation
witness may be nonunique when coordinates coincide. -/
theorem gaussian15_unique (ha : 1 < α) :
    Orbit11Opt false α h p ↔ ∃! i : ↥(fill15Keys n α h),
      ∃ σ : Equiv.Perm (Fin n), p = fill15Model i ∘ σ :=
  fill15_unique mid15_analytic tile15_complete ha

theorem gaussian15_keys (ha : 1 < α) (i : ↥(fill15Keys n α h)) :
    Orbit11Opt false α h (fill15Model i) := by
  apply (gaussian15_unique ha).mpr
  refine ⟨i,⟨Equiv.refl _,rfl⟩,fun j he => ?_⟩
  exact ((fill15_same ha i j).mp he).symm

end Selection