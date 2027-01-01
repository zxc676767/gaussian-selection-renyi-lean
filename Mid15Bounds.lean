import Phase15Balance
import Shift15Hessian

noncomputable section
open Real
namespace Selection

def mid15Real (a b u v c t : ℝ) := exp (c*t^2) * tri8Prob (a+u*t) (b+v*t)

theorem mid15_product (a b u v : ℝ) {c : ℝ} (hc : c < 1.15^2/2) :
    mid15Real a b u v c (1/2)*mid15Real a b u v c (-(1/2)) ≤
      (1.2*tri8Prob a b)^2 := by
  have hm := shift15_midpoint a b u v
  have he := phase15_exp hc
  have hp := pow_le_pow_left₀ (exp_pos _).le he 2
  have ht := mul_le_mul hp hm (mul_nonneg (shift15_positive _ _).le
    (shift15_positive _ _).le) (sq_nonneg _)
  unfold mid15Real
  simp only [neg_sq,mul_neg,mul_one_div,←sub_eq_add_neg]
  rw [
    show c*(1/2)^2 = c/4 by ring]
  linarith only [ht]

theorem mid15_balance (a b u v : ℝ) {c : ℝ} (hc : c < 1.15^2/2)
    {F : ℂ → ℂ} (hg : Phase15Good F)
    (he : ∀ t : ℝ, F t = (mid15Real a b u v c t:ℂ)) :
    tri8Prob a b/12 < ‖F Complex.I‖ := by
  have hp (t : ℝ) : 0 < mid15Real a b u v c t :=
    mul_pos (exp_pos _) (shift15_positive _ _)
  have h0 : F 0 = (tri8Prob a b:ℂ) := by simpa [mid15Real] using he 0
  have h1 := he (1/2)
  have h2 := he (-(1/2))
  rw [Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_ofNat] at h1
  rw [Complex.ofReal_neg,Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_ofNat] at h2
  exact phase15_balance hg h0 h1 h2 (shift15_positive _ _) (hp _) (hp _)
    (mid15_product _ _ _ _ hc)

end Selection