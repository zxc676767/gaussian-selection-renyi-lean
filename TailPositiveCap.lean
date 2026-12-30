import StrongShortDensity
import TailCert
import LongRatio
import MillsScale

noncomputable section
open Real Set ProbabilityTheory
namespace Selection

theorem positive_end_density :
    0.182 ≤ gaussianPDFReal 0 1 (5/4) ∧ gaussianPDFReal 0 1 (5/4) ≤ 0.185 := by
  rw [strong_pdf_id]
  have hl : 0.457 ≤ exp (-((5/4:ℝ)^2)/2) := by
    apply le_trans _ (SharpGap.pade_exp _)
    norm_num [SharpGap.num,SharpGap.den]
  have hu : exp (-((5/4:ℝ)^2)/2) ≤ 0.462 := by
    rw [neg_div, exp_neg,← one_div,div_le_iff₀ (exp_pos _)]
    apply le_trans _ (mul_le_mul_of_nonneg_left (SharpGap.pade_exp _) (by norm_num))
    norm_num [SharpGap.num,SharpGap.den]
  constructor
  · exact le_trans (by norm_num : (0.182:ℝ) ≤ 3989/10000*0.457)
      (mul_le_mul strong_omega_zero.1.le hl (by norm_num) (half_pos (gaussianOmega_pos _)).le)
  exact le_trans (mul_le_mul strong_omega_zero.2.le hu (exp_pos _).le (by norm_num))
    (by norm_num)

theorem positive_end :
    gaussianOmega (5/4) ≤ 0.208 ∧ hazardScale (5/4) ≤ 0.56 := by
  have hu : 0.8935 ≤ gaussianPhi (5/4) := by
    apply le_trans _ (strong_CDF_floor (by norm_num))
    unfold strongPrimitive
    linarith [strong_omega_zero.1]
  have hp := gaussianPhi_pos (5/4)
  have ht := gaussianPhi_mul_omega (5/4)
  obtain ⟨hl,hh⟩ := positive_end_density
  constructor
  · apply le_of_mul_le_mul_left _ hp
    linarith
  have hw : log (1/0.894) < 0.113 :=
    log_ceil_cert (by norm_num) 6 1 (by decide) (by norm_num)
  rw [log_div one_ne_zero (by norm_num),log_one] at hw
  have he := log_le_sub_one_of_pos (show 0 < 0.894/gaussianPhi (5/4) by positivity)
  rw [log_div (by norm_num) hp.ne'] at he
  have hs := mul_le_mul_of_nonneg_left he hp.le
  rw [mul_sub _ (_ / _) 1,mul_div_cancel₀ _ hp.ne',mul_one] at hs
  rw [hazardScale,div_le_iff₀ (gaussianOmega_pos _),normalLoss]
  apply le_of_mul_le_mul_left _ hp
  linarith only [hl,hs,hu,ht,mul_lt_mul_of_pos_left hw hp]

theorem positive_scale {y : ℝ} (hy : 0 ≤ y) (hy' : y ≤ 5/4) :
    hazardScale y ≤ 0.56 + 0.31 * (5/4-y) := by
  have hd (t : ℝ) (ht : 0 ≤ t) : -0.31 ≤ deriv hazardScale t := by
    have hs := millsScale_strict.monotone ht
    rw [show millsL 0 = gaussianOmega 0 by simp [millsL],mul_comm (gaussianOmega 0),
      mul_div_cancel_right₀ _ (gaussianOmega_pos _).ne',normalLoss,long_phi_zero,
      one_div,log_inv,neg_neg] at hs
    have hu := (le_div_iff₀ (gaussianOmega_pos t)).mp hs
    change log 2 * gaussianOmega t ≤ millsL t * normalLoss t at hu
    rw [(hazardScale_deriv t).deriv,(gaussianOmega_deriv t).deriv,
      le_div_iff₀ (pow_pos (gaussianOmega_pos _) _)]
    unfold millsL at hu
    linarith only [mul_le_mul_of_nonneg_right hu (gaussianOmega_pos t).le,
      mul_le_mul_of_nonneg_right (show (0.69:ℝ) ≤ log 2 by linarith [log_two_gt_d9])
        (sq_nonneg (gaussianOmega t))]
  rcases hy'.eq_or_lt with e|e
  · rw [e]
    linarith [positive_end.2]
  obtain ⟨z,hz,he⟩ := exists_hasDerivAt_eq_slope hazardScale (deriv hazardScale) e
    (fun t _ => (hazardScale_deriv t).continuousAt.continuousWithinAt)
    (fun t _ => (hazardScale_deriv t).differentiableAt.hasDerivAt)
  linarith [(le_div_iff₀ (sub_pos.mpr e)).mp ((hd z (hy.trans hz.1.le)).trans_eq he),
    positive_end.2]

end Selection
