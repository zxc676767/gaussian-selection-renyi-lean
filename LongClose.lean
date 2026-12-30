import TailNegative
import TailPositive
import TiltUpper

/-! The complete long-gap test for actual Gaussian products. -/
noncomputable section
open Real
namespace Selection
variable {n : ℕ} {p v : Fin n → ℝ} {α h : ℝ}

theorem gaussian_long_gap (hp : Law p) (hv : ∀ i, 0 < p i → v i ≤ 0)
    (ht : ∃ i, 0 < p i ∧ v i = 0) (x : ℝ)
    (hm : 5 ≤ gaussianM p v x) (hy : gaussianM p v x - x ≤ 5/4) :
    logGap (gaussianJ p v) x < (gaussianM p v x)^2 * log (1+x/gaussianM p v x) := by
  let m := gaussianM p v x
  let r := m/gaussianOmega (m-x)
  have he : r * gaussianOmega (m-x) = m := div_mul_cancel₀ _ (gaussianOmega_pos _).ne'
  obtain ⟨hr,hk⟩ := tilt_power_bound hp hv ht (x := x) (by linarith) rfl he
  apply hk.trans_lt
  rcases le_total m x with hx|hx
  · obtain ⟨i,hi,hv'⟩ := ht
    have hh : x/2 ≤ m := by
      simpa [m,gaussianM,hv'] using gaussianJ_slope hp hi v (-x)
    exact tail_negative hm hx hh hr
  exact tail_positive hm (sub_nonneg.mpr hx) hy hr he

theorem PriceSolution.three_of_short (hs : PriceSolution α h p v) (ha : 1 < α)
    (hshort : ∀ t : ℝ, 0 < t → gaussianM p v t ≤ 5 ∨ 5/4 ≤ gaussianM p v t - t →
      gaussianJ p v (-t) *
        ((gaussianM p v t)^2 - deriv (gaussianM p v) t) *
        ((gaussianM p v t)^2 - 2 * deriv (gaussianM p v) t) < gaussianM p v t / 3 →
      gaussianM p v t * deriv (deriv (gaussianM p v)) t < 2 * (deriv (gaussianM p v) t)^2) :
    (positiveMasses p).card ≤ 3 := by
  obtain ⟨_,_,_,hv⟩ := hs.price
  exact hs.three_of_residual_tests ha hshort
    (fun t _ _ hm _ hy => gaussian_long_gap hs.law (fun i hi => (hv i hi).1) hs.top t hm hy)

theorem PriceSolution.four_short (hs : PriceSolution α h p v) (ha : 1 < α)
    (h4 : 3 < (positiveMasses p).card) :
    let m := gaussianM p v
    let J := gaussianJ p v
    let β := α-1
    ∃ t : ℝ, 0 < t ∧ β*t^2 < 4 ∧ β*(m t)^2 < 1 ∧
      (m t < 5 ∧ t < 10 ∨ 5/4 < m t - t) ∧
      deriv m t = β*(m t)^2 ∧
      log (1+β*t*m t)/β ≤ logGap J t ∧
      2*(deriv m t)^2 ≤ m t * deriv (deriv m) t ∧
      J (-t) * (m t)^3 * (1-β) * (1-2*β) ≤ deriv (deriv (deriv J)) (-t) ∧
      deriv (deriv (deriv J)) (-t) < 1/3 := by
  obtain ⟨t,ht,he,hu,hc,hg,hd,hJ,hU⟩ := hs.four_moment_restriction ha h4
  refine ⟨t,ht,he,hu,?_,hc,hg,hd,hJ,hU⟩
  rcases lt_or_ge (gaussianM p v t) 5 with hm|hm
  · exact Or.inl ⟨hm,by linarith [hs.half_gap t]⟩
  right
  by_contra! hy
  obtain ⟨_,_,_,hv⟩ := hs.price
  exact (not_lt_of_ge hg) ((gaussian_long_gap hs.law (fun i hi => (hv i hi).1) hs.top t hm hy).trans
    (long_contact_conflict ht (gaussianM_pos hs.law v t) (sub_pos.mpr ha) hu))

end Selection
