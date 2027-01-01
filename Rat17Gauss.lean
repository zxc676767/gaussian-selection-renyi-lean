import Rat17Constant

noncomputable section
open Real Set MeasureTheory ProbabilityTheory
namespace Selection

def rat17Pdf (x : ℝ) := rat17Const * tri8Trunc 672 (-(x^2)/2)
def rat17Cdf (x : ℝ) := 1/2 + x*(rat17Const * tri8Poly 672 (-(x^2)/2))

theorem rat17_scaled {h t : ℝ} (hh : |h| ≤ 1) (he : |h-t| ≤ tri8Err 672 200) :
    |scoreNormalConst*h-rat17Const*t| ≤ 2/10^60 := by
  have hs : |rat17Const| ≤ 1 := by
    rw [abs_le]
    norm_num [rat17Const]
  exact (dot17_mul rat17_constant (he.trans rat17_small) hs hh).trans (by norm_num)

theorem rat17_pdf {x : ℝ} (hx : |x| ≤ 20) :
    |gaussianPDFReal 0 1 x - rat17Pdf x| ≤ 1/10^57 := by
  rw [scoreNormal_identity,rat17Pdf]
  have h : |exp (-(x^2)/2)| ≤ 1 := by
    rw [abs_of_pos (exp_pos _),exp_le_one_iff]
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by norm_num)
  exact (rat17_scaled h (tri8_exp_trunc (by norm_num) (rat17_arg hx))).trans (by norm_num)

theorem rat17_cdf {x : ℝ} (hx : |x| ≤ 20) :
    |gaussianPhi x - rat17Cdf x| ≤ 1/10^57 := by
  have h : |∫ t in (0:ℝ)..1, exp (-(x^2)/2*t^2)| ≤ 1 := by
    rw [←Real.norm_eq_abs]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := 1) ?_).trans_eq
      (by norm_num)
    intro t _
    rw [Real.norm_eq_abs,abs_of_pos (exp_pos _),exp_le_one_iff]
    exact mul_nonpos_of_nonpos_of_nonneg
      (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by norm_num)) (sq_nonneg _)
  have hs := rat17_scaled h (tri8_poly_error (N := 672) (by norm_num) (rat17_arg hx))
  rw [min12_phi_ray,rat17Cdf,add_sub_add_left_eq_sub,mul_assoc,←mul_sub,abs_mul]
  simp_rw [show ∀ t : ℝ, -(x^2*t^2)/2 = -(x^2)/2*t^2 by intro t;ring]
  exact (mul_le_mul hx hs (abs_nonneg _) (by norm_num)).trans (by norm_num)

end Selection
