import D17Moment
import Triad11Jensen
import Phase15Cdf

noncomputable section
open Complex ProbabilityTheory
namespace Selection

theorem quad17_mid (x t : ℝ) :
    gaussianPhi (x-t)*gaussianPhi (x+t) ≤ gaussianPhi x ^2 := by
  have h := (triad11_phi_tangents x t).2
  have k := (triad11_phi_tangents x (-t)).2
  rw [sub_neg_eq_add] at k
  have e : Real.log (gaussianPhi (x-t)) + Real.log (gaussianPhi (x+t)) ≤
      Real.log (gaussianPhi x) + Real.log (gaussianPhi x) := by linarith only [h,k]
  have he := Real.exp_le_exp.mpr e
  rwa [Real.exp_add,Real.exp_add,Real.exp_log (gaussianPhi_pos _),
    Real.exp_log (gaussianPhi_pos _),Real.exp_log (gaussianPhi_pos _),←sq] at he

theorem quad17_value (q x t : ℝ) :
    phase15Cdf q x t = (↑(Real.exp ((q*t)^2/2)*gaussianPhi (x-q*t)) : ℂ) := by
  rw [phase15Cdf,phase15Bias,phase15Shift,←ofReal_mul,←ofReal_sub,gauss15_cdf_real]
  simp only [ofReal_mul,ofReal_exp,ofReal_div,ofReal_pow,ofReal_ofNat]

theorem quad17_pair (q x : ℝ) (hq : |q| ≤ 1) :
    Real.exp ((q*(1/2))^2/2)*gaussianPhi (x-q*(1/2)) *
    (Real.exp ((q*(-(1/2)))^2/2)*gaussianPhi (x-q*(-(1/2)))) ≤
      (1.2*gaussianPhi x)^2 := by
  have hj := sq_le_sq.mpr (hq.trans (by norm_num : (1:ℝ) ≤ |(1:ℝ)|))
  have he := phase15_exp (x := q^2/2) (by linarith only [hj])
  have hh := mul_le_mul (pow_le_pow_left₀ (Real.exp_pos _).le he 2)
    (quad17_mid x (q*(1/2))) (mul_nonneg (gaussianPhi_pos _).le
      (gaussianPhi_pos _).le) (sq_nonneg _)
  rw [mul_neg,neg_sq,sub_neg_eq_add,show (q*(1/2))^2/2 = q^2/2/4 by ring]
  linarith only [hh]

/-- A zero-free horizontal strip, with a relative lower bound that
does not degrade at large negative real arguments. -/
theorem quad17_strip (z : ℂ) (hz : |z.im| ≤ 1) :
    gaussianPhi z.re/12 < Real.exp (-(z.im^2/2)) * ‖gauss15Φ z‖ := by
  let q := -z.im
  let x := z.re
  have hg : Phase15Good (phase15Cdf q x) := by
    simpa only [mul_one] using phase15_cdf_good phase15_one q x
  have h0 : phase15Cdf q x 0 = (gaussianPhi x:ℂ) := by
    simpa using quad17_value q x 0
  have h1 := quad17_value q x (1/2)
  have h2 := quad17_value q x (-(1/2))
  rw [ofReal_div,ofReal_one,ofReal_ofNat] at h1
  rw [ofReal_neg,ofReal_div,ofReal_one,ofReal_ofNat] at h2
  have h := phase15_balance hg h0 h1 h2 (gaussianPhi_pos _)
    (mul_pos (Real.exp_pos _) (gaussianPhi_pos _)) (mul_pos (Real.exp_pos _) (gaussianPhi_pos _))
    (quad17_pair _ _ (by simpa only [q,abs_neg] using hz))
  have he : (x:ℂ)-phase15Shift q I = z := by
    rw [phase15Shift,show (q:ℂ) = -(z.im:ℂ) from ofReal_neg _,neg_mul,sub_neg_eq_add]
    exact re_add_im _
  rw [phase15Cdf,he,norm_mul,phase15Bias,phase15Shift,mul_pow,I_sq,mul_neg_one,
      gauss15_norm_exp,div_ofNat_re,neg_re,←ofReal_pow,ofReal_re,show q^2 = z.im^2 by exact neg_sq _,
      neg_div] at h
  exact h

theorem quad17_ne {z : ℂ} (hz : |z.im| ≤ 1) : gauss15Φ z ≠ 0 := by
  intro h
  have ht := quad17_strip z hz
  rw [h,norm_zero,mul_zero] at ht
  exact not_lt_of_ge (div_nonneg (gaussianPhi_pos _).le (by norm_num)) ht

end Selection
