import Quad17Strip
import StripSupport

noncomputable section
open Complex ProbabilityTheory Set Metric
namespace Selection

theorem quad17_omega {z : ℂ} (hz : |z.im| ≤ 1) :
    ‖gauss15φ z / gauss15Φ z‖ ≤ 12 * gaussianOmega z.re := by
  have h := quad17_strip z hz
  rw [Real.exp_neg,inv_mul_eq_div,lt_div_iff₀ (Real.exp_pos _)] at h
  rw [norm_div,gauss15_density_mod,div_le_iff₀ (norm_pos_iff.mpr (quad17_ne hz)),
    gaussianOmega,←mul_div_assoc,div_mul_eq_mul_div,le_div_iff₀ (gaussianPhi_pos _)]
  linarith only [mul_le_mul_of_nonneg_left h.le (gaussianPDFReal_nonneg 0 1 z.re)]

theorem quad17_exp {z : ℂ} (hz : |z.im| ≤ 1) :
    Real.exp (z.im^2/2) ≤ 3 := by
  have h : z.im^2/2 ≤ 1 := by linarith only [sq_le_sq' (abs_le.mp hz).1 (abs_le.mp hz).2]
  exact (Real.exp_le_exp.mpr h).trans (by linarith only [Real.exp_one_lt_d9])

theorem quad17_small {z : ℂ} (hz : |z.im| ≤ 1) :
    ‖gauss15φ z‖ ≤ 3 ∧ ‖gauss15Φ z‖ ≤ 3 := by
  have hn : scoreNormalConst ≤ 1 := by
    have hh : 1 ≤ Real.sqrt (2*Real.pi) := by
      rw [Real.le_sqrt (by norm_num) (by positivity)]
      linarith only [Real.pi_gt_three]
    exact one_div_le_one_div_of_le (by norm_num : (0:ℝ)<1) hh |>.trans (by norm_num)
  constructor
  · exact (gauss15_density_bound z).trans
      ((mul_le_of_le_one_left (Real.exp_pos _).le hn).trans (quad17_exp hz))
  exact (gauss15_tilt z).trans ((mul_le_of_le_one_left (Real.exp_pos _).le
    (gaussianPhi_le_one _)).trans (quad17_exp hz))

def quad17Integrand (a b : ℝ) (z : ℂ) :=
  gauss15φ z * (z + gauss15φ z/gauss15Φ z) * gauss15Φ (z+a) * gauss15Φ (z+b)

theorem quad17_real (a b t : ℝ) : quad17Integrand a b t =
    (↑(d17Weight t * gaussianPhi (t+a) * gaussianPhi (t+b)):ℂ) := by
  rw [quad17Integrand,←ofReal_add,←ofReal_add,gauss15_density_real,gauss15_cdf_real,
    gauss15_cdf_real,gauss15_cdf_real]
  simp only [d17Weight,millsL,gaussianOmega,ofReal_mul,ofReal_add,ofReal_div]

theorem quad17_diff (a b : ℝ) {z : ℂ} (hz : |z.im| ≤ 1) :
    DifferentiableAt ℂ (quad17Integrand a b) z := by
  have h (t : ℝ) : DifferentiableAt ℂ (fun u => gauss15Φ (u+t)) z :=
    (gauss15_cdf _).differentiableAt.comp z (differentiableAt_id.add_const (t:ℂ))
  have hd := (gauss15_density z).differentiableAt
  exact ((hd.mul (differentiableAt_id.add
    (hd.div (gauss15_cdf z).differentiableAt (quad17_ne hz)))).mul (h a)).mul (h b)

theorem quad17_bound (a b : ℝ) {z : ℂ} (hz : |z.im| ≤ 1) (hr : ‖z‖ ≤ 16) :
    ‖quad17Integrand a b z‖ ≤ 10000 := by
  have h (t : ℝ) : ‖gauss15Φ (z+t)‖ ≤ 3 :=
    (quad17_small (z := z+t) (by simpa using hz)).2
  have hl : -16 ≤ z.re := (abs_le.mp ((Complex.abs_re_le_abs _).trans hr)).1
  have ht := (quad17_omega hz).trans (mul_le_mul_of_nonneg_left
    (strip_omega_bound (by norm_num : (0:ℝ) ≤ 16) hl) (by norm_num))
  have hq := (norm_add_le z _).trans (add_le_add hr ht)
  rw [quad17Integrand,norm_mul,norm_mul,norm_mul]
  calc
    _ ≤ 3*(16+12*((16:ℝ)+1))*3*3 := by
      gcongr
      · exact (quad17_small hz).1
      · exact h a
      · exact h b
    _ ≤ 10000 := by norm_num

end Selection
