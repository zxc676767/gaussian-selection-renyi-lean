import MinPricingAffine
import MinPricingOrder

/-! Positive affine multipliers for every Gaussian global minimum
of fixed Rényi entropy, including uniform faces and singletons. -/
noncomputable section
open MeasureTheory
namespace Selection
variable {n : ℕ} [NeZero n] {p c : Fin n → ℝ} {r : Fin n → Fin n} {i j : Fin n} {α : ℝ}

theorem gaussian_face_mass (hr : Active p r)
    (hc : ∀ u, gaussianFaceCost r p c ≤ gaussianFaceCost r p u) :
    pickMass (gaussianSpace n) (rule p (fun k x => x k) c) = p :=
  minimizing_mass (canonical_scores n).1 (fun k => measurable_pi_apply k)
    (canonical_scores n).2.2 hr c hc

theorem gaussian_face_price_le (hr : Active p r)
    (hc : ∀ u, gaussianFaceCost r p c ≤ gaussianFaceCost r p u)
    (hi : 0 < p i) (hij : p i ≤ p j) : c i ≤ c j := by
  by_contra! h
  have hs := winRegion_lt hi h
  rw [winRegion_mass hr, winRegion_mass hr, gaussian_face_mass hr hc] at hs
  exact (not_lt_of_ge hij) hs

theorem gaussian_min_price_all (ha : 1 < α) (hp : Law p) (hr : Active p r)
    (hmin : IsMinOn gaussianWidth {q | Law q ∧ entropy α q = entropy α p} p)
    (hc : ∀ u, gaussianFaceCost r p c ≤ gaussianFaceCost r p u) :
    ∃ η T : ℝ, 0 < T ∧ ∀ k, 0 < p k → c k = η + T * (p k)^(α-1) := by
  by_cases h : ∃ i j, 0 < p i ∧ p i < p j
  · obtain ⟨i, j, hi, hij⟩ := h
    exact gaussian_min_price ha hp hr hmin hc hi hij
  have he (i j) (hi : 0 < p i) : p j ≤ p i := le_of_not_gt fun hlt => h ⟨i,j,hi,hlt⟩
  obtain ⟨i, him⟩ := Finset.card_pos.mp (support_pos hp)
  have hi := mem_positiveSupport.mp him
  refine ⟨c i - (p i)^(α-1), 1, zero_lt_one, ?_⟩
  intro k hk
  have hk' := le_antisymm (he i k hi) (he k i hk)
  have heq : c k = c i := le_antisymm (gaussian_face_price_le hr hc hk hk'.le)
    (gaussian_face_price_le hr hc hi hk'.ge)
  rw [heq, hk', one_mul, sub_add_cancel]


theorem gaussian_face_translate (hp : Law p) (r : Fin n → Fin n) (c : Fin n → ℝ) (a : ℝ) :
    gaussianFaceCost r p (fun i => c i - a) = gaussianFaceCost r p c := by
  unfold gaussianFaceCost cost
  have he := faceB_translate (canonical_scores n).1 (r := r) (a := a)
    (d := fun i => c i - a) (c := c) (fun _ => rfl)
  rw [he]
  simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hp.2, one_mul]
  ring

/-- A normalized minimizing price exists, realizes p by the Gaussian
winner and obeys the affine pricing equation at each positive label. -/
theorem gaussian_min_normalized (ha : 1 < α) (hp : Law p) (hr : Active p r)
    (hmin : IsMinOn gaussianWidth {q | Law q ∧ entropy α q = entropy α p} p) :
    ∃ (v : Fin n → ℝ) (η T : ℝ), 0 < T ∧
      (∃ i, 0 < p i ∧ v i = 0) ∧
      (∀ u, gaussianFaceCost r p v ≤ gaussianFaceCost r p u) ∧
      pickMass (gaussianSpace n) (rule p (fun k x => x k) v) = p ∧
      ∀ i, 0 < p i → v i ≤ 0 ∧ v i = η + T * (p i)^(α-1) := by
  obtain ⟨c, hc⟩ := face_minimum (canonical_scores n).1 (canonical_scores n).2.1 hp hr
  obtain ⟨j, hj, hj'⟩ := Finset.exists_max_image (positiveSupport p) c
    (Finset.card_pos.mp (support_pos hp))
  let v := fun i => c i - c j
  have hv : ∀ u, gaussianFaceCost r p v ≤ gaussianFaceCost r p u := fun u =>
    (gaussian_face_translate hp r c (c j)).trans_le (hc u)
  obtain ⟨η, T, hT, he⟩ := gaussian_min_price_all ha hp hr hmin hv
  exact ⟨v, η, T, hT, ⟨j, mem_positiveSupport.mp hj, sub_self _⟩, hv,
    gaussian_face_mass hr hv, fun i hi =>
      ⟨sub_nonpos.mpr (hj' i (mem_positiveSupport.mpr hi)), he i hi⟩⟩

end Selection
