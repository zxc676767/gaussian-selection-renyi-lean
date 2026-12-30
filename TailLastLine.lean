import LongTangent
import LongRatio
import StrongShortDensity

/-! Two elementary supporting lines for the terminal comparison.
The estimate at minus one half follows from a cubic bound for the
exponential and a single integration of its tangent lower bound. -/
noncomputable section
open Real Set ProbabilityTheory
namespace Selection

theorem last_pdf_zero : 0.398 ≤ gaussianOmega 0 / 2 ∧ gaussianOmega 0 / 2 ≤ 0.4 := by
  have hl : 2.5 ≤ √(2*π) := Real.le_sqrt_of_sq_le (by linarith [Real.pi_gt_d2])
  have hr : √(2*π) ≤ 2.51 := Real.sqrt_le_iff.mpr ⟨by norm_num,by linarith [Real.pi_lt_d4]⟩
  have hp : 0 < √(2*π) := by positivity
  rw [long_omega_zero,show 2/√(2*π)/2 = 1/√(2*π) by ring,le_div_iff₀ hp,div_le_iff₀ hp]
  constructor <;> linarith only [hl,hr]

theorem last_half_phi : gaussianPhi (-1/2) ≤ 0.31 := by
  let a := gaussianOmega 0 / 2
  have ha : 0.398 ≤ a := last_pdf_zero.1
  have hd (t : ℝ) := (gaussianPhi_deriv t).sub
    (((hasDerivAt_id' t).sub (((hasDerivAt_id' t).pow 3).div_const 6)).const_mul a)
  have hm : Monotone (fun t => gaussianPhi t - a*(t-t^3/6)) := by
    apply monotone_of_deriv_nonneg (fun t => (hd t).differentiableAt)
    intro t
    rw [(hd t).deriv,strong_pdf_id]
    norm_num
    unfold a
    linarith only [mul_le_mul_of_nonneg_left (add_one_le_exp (-(t^2)/2))
      (show 0 ≤ gaussianOmega 0 / 2 from (by linarith [last_pdf_zero.1]))]
  have hh : gaussianPhi (-1/2) - a*(-1/2-(-1/2)^3/6) ≤
      gaussianPhi 0 - a*(0-0^3/6) := hm (by norm_num : (-1:ℝ)/2 ≤ 0)
  rw [short_phi_zero] at hh
  linarith only [hh,ha]

theorem last_half_omega : 1.13 ≤ gaussianOmega (-1/2) := by
  have he : 0.882 ≤ exp (-((-1/2:ℝ)^2)/2) := by
    rw [show -((-1/2:ℝ)^2)/2 = -(1/8) by norm_num]
    exact le_trans (by norm_num) (strong_exp_cubic (by norm_num : (0:ℝ) ≤ 1/8))
  have ht := mul_le_mul last_pdf_zero.1 he (by norm_num) (by linarith [last_pdf_zero.1])
  rw [← strong_pdf_id,← gaussianPhi_mul_omega] at ht
  apply le_of_mul_le_mul_left _ (gaussianPhi_pos (-1/2))
  linarith only [ht,last_half_phi]

theorem last_omega {x : ℝ} (hx : 1/2 ≤ x) : 0.775 + 0.71*x ≤ gaussianOmega (-x) := by
  have h := long_omega_tangent (-1/2) (-x)
  rw [(gaussianOmega_deriv _).deriv] at h
  have hm : 0.71 ≤ (-1/2 + gaussianOmega (-1/2))*gaussianOmega (-1/2) := by
    linarith only [last_half_omega,sq_nonneg (gaussianOmega (-1/2)-1.13)]
  linarith only [h,last_half_omega,mul_le_mul_of_nonneg_right hm (sub_nonneg.mpr hx)]

theorem last_cdf {x : ℝ} (hx : 1/2 ≤ x) : gaussianPhi x ≤ 0.5 + 0.4*x := by
  have hd (t : ℝ) := ((hasDerivAt_id' t).const_mul (0.4:ℝ)).sub (gaussianPhi_deriv t)
  have hm : Monotone (fun t => 0.4*t-gaussianPhi t) := by
    apply monotone_of_deriv_nonneg (fun t => (hd t).differentiableAt)
    intro t
    rw [(hd t).deriv,mul_one,sub_nonneg,strong_pdf_id]
    exact (mul_le_of_le_one_right (by linarith [last_pdf_zero.1])
      (exp_le_one_iff.mpr (by nlinarith))).trans last_pdf_zero.2
  have hh : 0.4*0-gaussianPhi 0 ≤ 0.4*x-gaussianPhi x := hm (by linarith only [hx] : 0 ≤ x)
  rw [short_phi_zero] at hh
  linarith only [hh]

end Selection
