import Mid15Bounds
import Lift15Good
import Gauss15Close

noncomputable section
open Complex
namespace Selection

theorem mid15_real (a b u v c t : ℝ) :
    mid15F a b u v c t = (mid15Real a b u v c t:ℂ) := by
  unfold mid15F mid15Real
  rw [←ofReal_pow,←ofReal_mul,←ofReal_mul,←ofReal_add,←ofReal_mul,←ofReal_add,
    gauss15_p_real]
  simp only [ofReal_mul,ofReal_exp,ofReal_pow]

theorem mid15_imag (a b : ℂ) :
    ‖mid15F a.re b.re a.im b.im (gauss15Charge a b) I‖ =
      Real.exp (-(gauss15Charge a b))*‖gauss15P a b‖ := by
  unfold mid15F
  rw [I_sq,mul_neg_one,re_add_im,re_add_im,norm_mul,gauss15_norm_exp,neg_re,ofReal_re]

theorem mid15_lower : Gauss15Lower := by
  intro a b h
  have hc : gauss15Charge a b < 1.15^2/2 := by
    unfold gauss15Charge
    linarith only [h.2.2.2]
  have he := mid15_balance a.re b.re a.im b.im hc (mid15_good a b)
    (mid15_real _ _ _ _ _)
  rw [mid15_imag,Real.exp_neg,inv_mul_eq_div,lt_div_iff₀ (Real.exp_pos _)] at he
  unfold gauss15Scale
  linarith only [he]

theorem mid15_ratio : Gauss15Ratio := mid15_lower.ratio

theorem mid15_nonzero : Gauss15Nonzero := mid15_ratio.nonzero

theorem mid15_analytic : Node12Analytic := gauss15_analytic mid15_ratio

end Selection