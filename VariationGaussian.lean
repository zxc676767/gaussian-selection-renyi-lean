import VariationProbe
import VariationFace
import ScoreDeriv

/-! The diagonal second-variation obstruction for a local minimum
of the actual Gaussian width on its positive face. -/
noncomputable section
open Real MeasureTheory Filter
open scoped Topology
namespace Selection

variable {n : ℕ} [NeZero n] {c ξ : Fin n → ℝ} {r : Fin n → Fin n}
  {u w : ℝ → Fin n → ℝ} {α h T η t H : ℝ} {D : ℝ → ℝ}

theorem variation_probe_eq (ha : 1 < α) (ht : Law (u t))
    (he : entropy α (u t) = h) (hs : positiveSupport (u t) = positiveSupport (u 0))
    (T η : ℝ) (c ξ : Fin n → ℝ) (r : Fin n → Fin n) :
    variationProbe (positiveSupport (u 0)) α T η c ξ (variationB r c ξ) u t =
      cost (gaussianSpace n) (fun i x => x i) r (u t) (variationOffset c ξ t) +
      (T/α*exp ((1-α)*h) + η) := by
  let A := fun i => variationTerm α T η (c i) (ξ i) (fun z => u z i) t
  have hw : ∑ i ∈ positiveSupport (u 0), A i = ∑ i, A i := by
    rw [← hs]
    apply Finset.sum_subset (Finset.subset_univ _)
    intro i _ hi
    rw [mem_positiveSupport] at hi
    have hz := le_antisymm (le_of_not_gt hi) (ht.1 i)
    simp [A,variationTerm,hz,Real.zero_rpow (by linarith : α ≠ 0)]
  have hw' : ∑ i, A i = T/α*exp ((1-α)*h) + η - ∑ i, u t i * variationOffset c ξ t i := by
    rw [← (entropy_fiber_eq_power ht ha h).mp he]
    calc
      _ = ∑ i, (T/α*(u t i)^α + η*u t i - u t i * variationOffset c ξ t i) := by
        apply Finset.sum_congr rfl
        intro i _
        unfold A variationTerm variationOffset
        ring
      _ = _ := by
        rw [Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,
          ← Finset.mul_sum, ht.2,mul_one]
  change variationB r c ξ t + ∑ i ∈ positiveSupport (u 0), A i = _
  rw [hw,hw',variationB,cost]
  ring

theorem PriceSolution.variation_second (hs : PriceSolution α h (u 0) c)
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
    (hD : ∀ᶠ t in 𝓝 (0:ℝ), HasDerivAt (variationB r c ξ) (D t) t)
    (hH : HasDerivAt D H 0) :
    0 ≤ H + ∑ i ∈ positiveSupport (u 0),
      (T*(α-1)*(u 0 i)^(α-1-1)*(w 0 i)^2 - 2*ξ i*w 0 i) := by
  apply variation_probe_test ha _ _ hw hc hD hH
  · have hmin := hs.variation_min hr hm hu hf ξ
    show ∀ᶠ t in 𝓝 (0:ℝ),
      variationProbe (positiveSupport (u 0)) α T η c ξ (variationB r c ξ) u 0 ≤
      variationProbe (positiveSupport (u 0)) α T η c ξ (variationB r c ξ) u t
    filter_upwards [hmin,hf] with t ht he
    rw [variation_probe_eq (u := u) (t := 0) ha hs.law hs.level rfl,
      variation_probe_eq ha he.1 he.2.1 he.2.2]
    exact add_le_add_right ht _
  filter_upwards [hf,hd] with t hu' hd' i hi
  exact ⟨mem_positiveSupport.mp (hu'.2.2.symm ▸ hi),hd' i hi⟩

def diagonalDirection (u c d : Fin n → ℝ) (i : Fin n) :=
  d i / deriv (gaussianJ u c) (c i)

theorem PriceSolution.variation_diagonal (hs : PriceSolution α h (u 0) c)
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
    (hD : ∀ᶠ t in 𝓝 (0:ℝ), HasDerivAt (variationB r c
      (diagonalDirection (u 0) c (w 0))) (D t) t)
    (hH : HasDerivAt D H 0)
    (hupper : H ≤ ∑ i ∈ positiveSupport (u 0), deriv (gaussianJ (u 0) c) (c i) *
      (diagonalDirection (u 0) c (w 0) i)^2) :
    0 ≤ ∑ i ∈ positiveSupport (u 0),
      (T*(α-1)*(u 0 i)^(α-1-1) - 1/deriv (gaussianJ (u 0) c) (c i))*(w 0 i)^2 :=
  Selection.variation_diagonal (L := fun i => deriv (gaussianJ (u 0) c) (c i))
    (fun i _ => gaussianJ_deriv_pos hs.law c (c i)) hupper
    (hs.variation_second hr ha hm hu hf hd hw hc hD hH)

end Selection
