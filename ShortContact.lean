import ShortBound
import ShortMoment
import ContactRegion

/-! A direct sufficient test and a restricted search for possible
contacts. The absolute Gaussian third derivative is no longer an input. -/
noncomputable section
open Real
namespace Selection
variable {n : ℕ} {p v : Fin n → ℝ} {α h : ℝ}

theorem short_integral_region (hp : Law p) (v : Fin n → ℝ) (x : ℝ)
    (hr : gaussianM p v x / 3 ≤ gaussianJ p v (-x) *
      ((gaussianM p v x)^2 - deriv (gaussianM p v) x) *
      ((gaussianM p v x)^2 - 2 * deriv (gaussianM p v) x)) :
    gaussianM p v x * deriv (deriv (gaussianM p v)) x <
      2 * (deriv (gaussianM p v) x)^2 := by
  apply (short_moment_iff hp v x).mpr
  refine lt_of_lt_of_le ?_ hr
  simpa only [mul_one_div] using mul_lt_mul_of_pos_left
    (gaussianJ_third_lt_third hp v (-x)) (gaussianM_pos hp v x)

theorem short_contact_region (hp : Law p) (v : Fin n → ℝ) (x β : ℝ)
    (hc : deriv (gaussianM p v) x = β * (gaussianM p v x)^2)
    (hr : 1/3 ≤ gaussianJ p v (-x) * (gaussianM p v x)^3 * (1-β) * (1-2*β)) :
    gaussianM p v x * deriv (deriv (gaussianM p v)) x <
      2 * (deriv (gaussianM p v) x)^2 :=
  (short_contact_iff hp v x β hc).mpr ((gaussianJ_third_lt_third hp v (-x)).trans_le hr)

theorem PriceSolution.four_moment_restriction (hs : PriceSolution α h p v) (ha : 1 < α)
    (h4 : 3 < (positiveMasses p).card) :
    let m := gaussianM p v
    let J := gaussianJ p v
    let β := α-1
    ∃ t : ℝ, 0 < t ∧ β*t^2 < 4 ∧ β*(m t)^2 < 1 ∧
      deriv m t = β*(m t)^2 ∧
      log (1+β*t*m t)/β ≤ logGap J t ∧
      2*(deriv m t)^2 ≤ m t * deriv (deriv m) t ∧
      J (-t) * (m t)^3 * (1-β) * (1-2*β) ≤ deriv (deriv (deriv J)) (-t) ∧
      deriv (deriv (deriv J)) (-t) < 1/3 := by
  obtain ⟨t,ht,hsq,hu,hc,hg,hd⟩ := hs.four_localized ha h4
  exact ⟨t,ht,hsq,hu,hc,hg,hd,le_of_not_gt (fun H =>
    (not_lt_of_ge hd) ((short_contact_iff hs.law v t (α-1) hc).mpr H)),
    gaussianJ_third_lt_third hs.law v (-t)⟩

end Selection
