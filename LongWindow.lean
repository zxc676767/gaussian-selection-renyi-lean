import ShortContact
import LongEstimate
import ThresholdReduction

/-! Residual scalar tests and joint restrictions on a hypothetical
four-level solution. The long-gap tail is unconditional. -/
noncomputable section
open Real Set
namespace Selection
variable {n : ℕ} {p v : Fin n → ℝ} {α h : ℝ}

theorem PriceSolution.three_of_residual_tests (hs : PriceSolution α h p v) (ha : 1 < α)
    (hshort : ∀ t : ℝ, 0 < t → gaussianM p v t ≤ 5 ∨ 5/4 ≤ gaussianM p v t - t →
      gaussianJ p v (-t) *
        ((gaussianM p v t)^2 - deriv (gaussianM p v) t) *
        ((gaussianM p v t)^2 - 2 * deriv (gaussianM p v) t) < gaussianM p v t / 3 →
      gaussianM p v t * deriv (deriv (gaussianM p v)) t < 2 * (deriv (gaussianM p v) t)^2)
    (hlong : ∀ t : ℝ, 0 < t → t < 24 → 5 ≤ gaussianM p v t → gaussianM p v t < 12 →
      gaussianM p v t - t ≤ 5/4 →
      logGap (gaussianJ p v) t < (gaussianM p v t)^2 * log (1+t/gaussianM p v t)) :
    (positiveMasses p).card ≤ 3 := by
  apply hs.three_of_scalar_tests ha
  · intro t ht hr
    by_cases hb : gaussianM p v t / 3 ≤ gaussianJ p v (-t) *
        ((gaussianM p v t)^2 - deriv (gaussianM p v) t) *
        ((gaussianM p v t)^2 - 2 * deriv (gaussianM p v) t)
    · exact short_integral_region hs.law v t hb
    exact hshort t ht hr (lt_of_not_ge hb)
  intro t ht hm hy
  rcases lt_or_ge (gaussianM p v t) 12 with hu|hu
  · exact hlong t ht (by linarith [hs.half_gap t]) hm hu hy
  obtain ⟨_,_,_,hv⟩ := hs.price
  exact gaussian_long_large hs.law (fun i hi => (hv i hi).1) hs.top t hu hy

theorem long_contact_conflict {t m β : ℝ} (ht : 0 < t) (hm : 0 < m) (hb : 0 < β)
    (hu : β * m^2 < 1) :
    m^2 * log (1+t/m) < log (1+β*t*m)/β := by
  have h := threshold_strictAnti (mul_pos ht hm)
    (show β ∈ Ioi 0 from hb) (show 1/m^2 ∈ Ioi 0 from (show 0 < 1/m^2 by positivity))
    ((lt_div_iff₀ (by positivity)).mpr hu)
  have he : 1 / m^2 * (t*m) = t/m := by field_simp; ring
  dsimp only at h
  rw [he,← mul_assoc β t m,div_div_eq_mul_div,div_one,mul_comm (log _)] at h
  exact h

theorem PriceSolution.four_window (hs : PriceSolution α h p v) (ha : 1 < α)
    (h4 : 3 < (positiveMasses p).card) :
    let m := gaussianM p v
    let J := gaussianJ p v
    let β := α-1
    ∃ t : ℝ, 0 < t ∧ β*t^2 < 4 ∧ β*(m t)^2 < 1 ∧
      (m t < 12 ∧ t < 24 ∨ 5/4 < m t - t) ∧
      deriv m t = β*(m t)^2 ∧
      log (1+β*t*m t)/β ≤ logGap J t ∧
      2*(deriv m t)^2 ≤ m t * deriv (deriv m) t ∧
      J (-t) * (m t)^3 * (1-β) * (1-2*β) ≤ deriv (deriv (deriv J)) (-t) ∧
      deriv (deriv (deriv J)) (-t) < 1/3 ∧
      (123/100 ≤ α → ∀ i, 0 < p i → -(9/2) < v i ∧ v i ≤ 0) := by
  obtain ⟨t,ht,he,hu,hc,hg,hd,hJ,hU⟩ := hs.four_moment_restriction ha h4
  refine ⟨t,ht,he,hu,?_,hc,hg,hd,hJ,hU,fun hα => hs.short_if_three hα (by omega)⟩
  rcases lt_or_ge (gaussianM p v t) 12 with hm | hm
  · exact Or.inl ⟨hm,by linarith [hs.half_gap t]⟩
  right
  by_contra! hy
  obtain ⟨_,_,_,hv⟩ := hs.price
  exact (not_lt_of_ge hg) ((gaussian_long_large hs.law (fun i hi => (hv i hi).1) hs.top t hm hy).trans
    (long_contact_conflict ht (gaussianM_pos hs.law v t) (sub_pos.mpr ha) hu))

end Selection
