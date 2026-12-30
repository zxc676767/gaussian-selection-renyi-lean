import DualPoint
import DualCdf
import DualSum
import VariationGaussian

/-! The Gaussian diagonal test along a feasible path, obtained by
integrating a separable upper bound for the entire step. -/
noncomputable section
open Real MeasureTheory Filter
open scoped Topology
namespace Selection
variable {n : ℕ} [NeZero n] {c : Fin n → ℝ} {r : Fin n → Fin n}
  {u w : ℝ → Fin n → ℝ} {α h T η : ℝ}

theorem variation_dual_sum {p : Fin n → ℝ} (hp : Law p) (hr : Active p r)
    (c ξ : Fin n → ℝ) (t : ℝ) :
    variationB r c ξ t - variationB r c ξ 0 ≤ dualSum p c ξ t := by
  obtain ⟨hi,he⟩ := dual_cdf hp hr c (variationOffset c ξ t)
  unfold variationB
  rw [show variationOffset c ξ 0 = c by ext i; simp [variationOffset], ← he]
  exact dual_integral_bound hp c (variationOffset c ξ t) hi

theorem PriceSolution.dual_second (hs : PriceSolution α h (u 0) c)
    (hr : Active (u 0) r) (ha : 1 < α)
    (hm : IsLocalMinOn gaussianWidth
      {q | Law q ∧ entropy α q = h ∧ positiveSupport q = positiveSupport (u 0)} (u 0))
    (hu : ContinuousAt u 0)
    (hf : ∀ᶠ t in 𝓝 (0:ℝ), Law (u t) ∧ entropy α (u t) = h ∧
      positiveSupport (u t) = positiveSupport (u 0))
    (hd : ∀ᶠ t in 𝓝 (0:ℝ), ∀ i ∈ positiveSupport (u 0),
      HasDerivAt (fun z => u z i) (w t i) t)
    (hw : ∀ i ∈ positiveSupport (u 0), ContinuousAt (fun z => w z i) 0)
    (hc : ∀ i ∈ positiveSupport (u 0), c i = η + T * (u 0 i)^(α-1))
    (ξ : Fin n → ℝ) :
    0 ≤ (∑ i ∈ positiveSupport (u 0), deriv (gaussianJ (u 0) c) (c i) * (ξ i)^2) +
      ∑ i ∈ positiveSupport (u 0),
        (T*(α-1)*(u 0 i)^(α-1-1)*(w 0 i)^2 - 2*ξ i*w 0 i) := by
  obtain ⟨D,hD,hH⟩ := dual_sum_deriv hs.law c ξ
  apply variation_probe_test ha _ _ hw hc (Eventually.of_forall hD) hH
  · have hmin : IsLocalMin
        (variationProbe (positiveSupport (u 0)) α T η c ξ (variationB r c ξ) u) 0 := by
      have hmin := hs.variation_min hr hm hu hf ξ
      show ∀ᶠ t in 𝓝 (0:ℝ),
        variationProbe (positiveSupport (u 0)) α T η c ξ (variationB r c ξ) u 0 ≤
        variationProbe (positiveSupport (u 0)) α T η c ξ (variationB r c ξ) u t
      filter_upwards [hmin,hf] with t ht he
      rw [variation_probe_eq (u := u) (t := 0) ha hs.law hs.level rfl,
        variation_probe_eq ha he.1 he.2.1 he.2.2]
      exact add_le_add_right ht _
    show ∀ᶠ t in 𝓝 (0:ℝ),
      variationProbe (positiveSupport (u 0)) α T η c ξ (dualSum (u 0) c ξ) u 0 ≤
      variationProbe (positiveSupport (u 0)) α T η c ξ (dualSum (u 0) c ξ) u t
    filter_upwards [hmin] with t ht
    have hbound := variation_dual_sum hs.law hr c ξ t
    unfold variationProbe at ht ⊢
    rw [dual_sum_zero]
    linarith only [ht,hbound]
  filter_upwards [hf,hd] with t hu' hd' i hi
  exact ⟨mem_positiveSupport.mp (hu'.2.2.symm ▸ hi),hd' i hi⟩

theorem PriceSolution.dual_diagonal (hs : PriceSolution α h (u 0) c)
    (hr : Active (u 0) r) (ha : 1 < α)
    (hm : IsLocalMinOn gaussianWidth
      {q | Law q ∧ entropy α q = h ∧ positiveSupport q = positiveSupport (u 0)} (u 0))
    (hu : ContinuousAt u 0)
    (hf : ∀ᶠ t in 𝓝 (0:ℝ), Law (u t) ∧ entropy α (u t) = h ∧
      positiveSupport (u t) = positiveSupport (u 0))
    (hd : ∀ᶠ t in 𝓝 (0:ℝ), ∀ i ∈ positiveSupport (u 0),
      HasDerivAt (fun z => u z i) (w t i) t)
    (hw : ∀ i ∈ positiveSupport (u 0), ContinuousAt (fun z => w z i) 0)
    (hc : ∀ i ∈ positiveSupport (u 0), c i = η + T * (u 0 i)^(α-1)) :
    0 ≤ ∑ i ∈ positiveSupport (u 0),
      (T*(α-1)*(u 0 i)^(α-1-1) - 1/deriv (gaussianJ (u 0) c) (c i))*(w 0 i)^2 :=
  Selection.variation_diagonal (L := fun i => deriv (gaussianJ (u 0) c) (c i))
    (fun i _ => gaussianJ_deriv_pos hs.law c (c i)) le_rfl
    (hs.dual_second hr ha hm hu hf hd hw hc (diagonalDirection (u 0) c (w 0)))

end Selection
