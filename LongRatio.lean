import MillsSqrt
import ThresholdForms
import Mathlib.Data.Complex.ExponentialBounds

noncomputable section
open Real Set
namespace Selection

def hazardScale (y : ℝ) := normalLoss y / gaussianOmega y

theorem hazardScale_deriv (y : ℝ) :
    HasDerivAt hazardScale
      ((-gaussianOmega y * gaussianOmega y - normalLoss y * deriv gaussianOmega y) /
        (gaussianOmega y)^2) y :=
  (normalLoss_deriv y).div (gaussianOmega_deriv y).differentiableAt.hasDerivAt
    (gaussianOmega_pos y).ne'

theorem hazardScale_anti : StrictAnti hazardScale := by
  apply strictAnti_of_deriv_neg
  intro y
  rw [(hazardScale_deriv y).deriv,(gaussianOmega_deriv y).deriv]
  apply div_neg_of_neg_of_pos _ (pow_pos (gaussianOmega_pos y) _)
  have h := mul_lt_mul_of_pos_right (mills_loss_strict y) (gaussianOmega_pos y)
  unfold millsL at h
  linarith

theorem hazardScale_rise : StrictMono (fun y => hazardScale y + y/2) := by
  apply strictMono_of_deriv_pos
  intro y
  rw [((hazardScale_deriv y).add ((hasDerivAt_id' y).div_const 2)).deriv]
  rw [← neg_lt_iff_pos_add, lt_div_iff₀ (pow_pos (gaussianOmega_pos y) 2)]
  have h := lossCurvature_pos y
  unfold lossCurvature at h
  linarith

theorem long_phi_zero : gaussianPhi 0 = 1/2 := by
  have h := triad_phi_add_neg 0
  rw [neg_zero] at h
  linarith

theorem long_omega_zero : gaussianOmega 0 = 2 / √(2*π) := by
  rw [gaussianOmega, SharpGap.pdf_eq, long_phi_zero]
  simp only [SharpGap.ga, SharpGap.wo, zero_pow (by decide : (2:ℕ) ≠ 0),
    neg_zero, zero_div,exp_zero]
  ring

theorem long_sqrt_bound : √(2*π) < 63/25 :=
  (sqrt_lt (by positivity) (by norm_num)).mpr (by linarith [pi_lt_d4])

theorem hazardScale_zero : hazardScale 0 < 7/8 := by
  rw [hazardScale,normalLoss,long_phi_zero,long_omega_zero,
    one_div,log_inv,neg_neg,div_div_eq_mul_div]
  linarith [mul_lt_mul_of_pos_left long_sqrt_bound (log_pos (by norm_num : (1:ℝ)<2)),
    log_two_lt_d9]

theorem hazardScale_bound (y : ℝ) : hazardScale y ≤ 7/8 + max (-y) 0 / 2 := by
  rcases le_total y 0 with h|h
  · rw [max_eq_left (neg_nonneg.mpr h)]
    have hh : hazardScale y + y/2 ≤ hazardScale 0 + 0/2 := hazardScale_rise.monotone h
    linarith [hazardScale_zero]
  rw [max_eq_right (neg_nonpos.mpr h)]
  linarith [hazardScale_anti.antitone h,hazardScale_zero]

end Selection
