import LongClose
import MomentShortIntegral

/-! The unique remaining scalar test in the three-level reduction. -/
noncomputable section
open Real
namespace Selection
variable {n : ℕ} {p : Fin n → ℝ}

theorem PriceSolution.three_of_short_cuts {v : Fin n → ℝ} {α h : ℝ}
    (hs : PriceSolution α h p v) (ha : 1 < α)
    (hshort : ∀ t : ℝ, 0 < t → gaussianM p v t ≤ 5 ∨ 5/4 ≤ gaussianM p v t - t →
      gaussianJ p v (-t) *
        ((gaussianM p v t)^2 - deriv (gaussianM p v) t) *
        ((gaussianM p v t)^2 - 2 * deriv (gaussianM p v) t) <
          gaussianM p v t * shortThirdCap p v (-t) →
      gaussianM p v t * deriv (deriv (gaussianM p v)) t < 2 * (deriv (gaussianM p v) t)^2) :
    (positiveMasses p).card ≤ 3 := by
  obtain ⟨_,_,_,hv⟩ := hs.price
  exact hs.three_of_cut_tests ha hshort
    (fun t _ _ hm _ hy => gaussian_long_gap hs.law (fun i hi => (hv i hi).1) hs.top t hm hy)

variable {v : Fin n → ℝ} {α h : ℝ}
theorem PriceSolution.four_tight (hs : PriceSolution α h p v) (ha : 1 < α)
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
      deriv (deriv (deriv J)) (-t) < shortThirdCap p v (-t) ∧
      shortThirdCap p v (-t) ≤ 297/1000 := by
  obtain ⟨t,ht,he,hu,hw,hc,hg,hd,hJ,_⟩ := hs.four_short ha h4
  exact ⟨t,ht,he,hu,hw,hc,hg,hd,hJ,gaussianJ_third_cuts hs.law v (-t),
    short_third_cap_le p v (-t)⟩

end Selection
