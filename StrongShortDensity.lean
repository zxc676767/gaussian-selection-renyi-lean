import ShortBaseline
import PadeExp
import Mathlib.Data.Complex.ExponentialBounds

noncomputable section
open Real ProbabilityTheory MeasureTheory Set
namespace Selection

theorem strong_exp_cubic {u : ℝ} (hu : 0 ≤ u) :
    1-u+u^2/2-u^3/6 ≤ exp (-u) := by
  apply le_trans _ (SharpGap.pade_exp _)
  rw [le_div_iff₀ (SharpGap.den_pos _)]
  unfold SharpGap.num SharpGap.den
  linarith [pow_nonneg hu 4,pow_nonneg hu 5]

theorem strong_pdf_id (x : ℝ) :
    gaussianPDFReal 0 1 x = (gaussianOmega 0/2) * exp (-(x^2)/2) := by
  have h := gaussianPhi_mul_omega 0
  rw [short_phi_zero] at h
  rw [show gaussianOmega 0 / 2 = gaussianPDFReal 0 1 0 by linarith]
  simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero, zero_pow
    (by decide : (2:ℕ) ≠ 0), neg_zero, zero_div, exp_zero]

theorem strong_omega_zero :
    3989/10000 < gaussianOmega 0/2 ∧ gaussianOmega 0/2 < 2/5 := by
  have h := gaussianPhi_mul_omega 0
  rw [short_phi_zero] at h
  have h' := congrArg (fun x : ℝ => x^2) h
  simp only [triad_pdf_sq, zero_pow (by decide : (2:ℕ) ≠ 0), mul_zero, exp_zero,
    mul_one, inv_pow, sq_sqrt (by positivity : 0 ≤ 2*π), mul_pow] at h'
  have hp : 0 < 2*π := by positivity
  have he : (gaussianOmega 0 / 2)^2 = 1/(2*π) := by rw [one_div]; linarith
  have hl : (3989/10000 : ℝ)^2 < (gaussianOmega 0 / 2)^2 := by
    rw [he,lt_div_iff₀ hp]
    linarith [pi_lt_d4]
  exact ⟨by nlinarith [gaussianOmega_pos 0],by nlinarith [short_omega_zero.2]⟩

def strongPrimitive (x : ℝ) := x - x^3/6 + x^5/40 - x^7/336

theorem strong_primitive_deriv (x : ℝ) : HasDerivAt strongPrimitive
    (1 - x^2/2 + (x^2/2)^2/2 - (x^2/2)^3/6) x := by
  have h := hasDerivAt_id' x
  convert ((h.sub ((h.pow 3).div_const 6)).add ((h.pow 5).div_const 40)).sub
    ((h.pow 7).div_const 336) using 1
  norm_num
  ring

theorem strong_CDF_floor {x : ℝ} (hx : 0 < x) :
    (gaussianOmega 0/2)*strongPrimitive x + 1/2 ≤ gaussianPhi x := by
  let f := fun u => gaussianPhi u - (gaussianOmega 0/2)*strongPrimitive u
  have hd (u : ℝ) := (gaussianPhi_deriv u).sub
    ((strong_primitive_deriv u).const_mul (gaussianOmega 0/2))
  have hm : Monotone f := by
    apply monotone_of_deriv_nonneg (fun u => (hd u).differentiableAt)
    intro u
    rw [(hd u).deriv,strong_pdf_id]
    apply sub_nonneg.mpr
    rw [show -(u^2)/2 = -(u^2/2) by ring]
    exact mul_le_mul_of_nonneg_left (strong_exp_cubic (by positivity))
      (half_pos (gaussianOmega_pos 0)).le
  have h := hm hx.le
  unfold f at h
  rw [short_phi_zero,show strongPrimitive 0 = 0 by norm_num [strongPrimitive]] at h
  linarith

theorem strong_CDF_ceil {x : ℝ} (hx : 0 < x) :
    gaussianPhi x < 2/5*x + 1/2 := by
  let f := fun u => gaussianPhi u - 2/5*u
  have hd (u : ℝ) := (gaussianPhi_deriv u).sub ((hasDerivAt_id' u).const_mul (2/5))
  have hm : StrictAnti f := by
    apply strictAnti_of_deriv_neg
    intro u
    rw [(hd u).deriv,strong_pdf_id,mul_one]
    have he : exp (-(u^2)/2) ≤ 1 := exp_le_one_iff.mpr (by nlinarith)
    exact sub_neg.mpr ((mul_le_of_le_one_right (half_pos (gaussianOmega_pos 0)).le he).trans_lt
      strong_omega_zero.2)
  have h := hm hx
  unfold f at h
  rw [short_phi_zero] at h
  linarith

theorem strong_phi_neg_one : gaussianPhi (-1) < 1588/10000 := by
  have h := strong_CDF_floor (x := 1) (by norm_num)
  unfold strongPrimitive at h
  linarith [strong_omega_zero.1,triad_phi_add_neg 1]

theorem strong_phi_half : 69/100 < gaussianPhi (1/2) ∧ gaussianPhi (1/2) < 7/10 := by
  have h := strong_CDF_floor (x := 1/2) (by norm_num)
  unfold strongPrimitive at h
  constructor <;> linarith [strong_omega_zero.1, strong_CDF_ceil (x := 1/2) (by norm_num)]

theorem strong_omega_half : 497/1000 < gaussianOmega (1/2) := by
  have h := gaussianPhi_mul_omega (1/2)
  rw [strong_pdf_id] at h
  have he : 7/8 ≤ exp (-((1/2:ℝ)^2)/2) := by linarith [add_one_le_exp (-((1/2:ℝ)^2)/2)]
  linarith [mul_le_mul strong_omega_zero.1.le he (by norm_num)
    (half_pos (gaussianOmega_pos 0)).le,
    mul_lt_mul_of_pos_right strong_phi_half.2 (gaussianOmega_pos (1/2))]

theorem strong_omega_neg_one : 1523/1000 < gaussianOmega (-1) := by
  have h := gaussianPhi_mul_omega (-1)
  rw [strong_pdf_id] at h
  have he : 6064/10000 ≤ exp (-((-1:ℝ)^2)/2) := by
    apply le_trans _ (SharpGap.pade_exp _)
    norm_num [SharpGap.num,SharpGap.den]
  linarith [mul_le_mul strong_omega_zero.1.le he (by norm_num)
    (half_pos (gaussianOmega_pos 0)).le,
    mul_lt_mul_of_pos_right strong_phi_neg_one (gaussianOmega_pos (-1))]

theorem strong_loss_neg_one : 184/100 < normalLoss (-1) := by
  have hp := gaussianPhi_pos (-1)
  have h := log_le_sub_one_of_pos (mul_pos (pow_pos hp 3) (pow_pos (by norm_num : (0:ℝ)<2) 8))
  rw [log_mul (by positivity) (by positivity), log_pow, log_pow] at h
  norm_num at h
  unfold normalLoss
  linarith [pow_le_pow_left₀ hp.le strong_phi_neg_one.le 3,log_two_gt_d9]

end Selection
