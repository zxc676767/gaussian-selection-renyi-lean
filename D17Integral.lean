import D17Moment
import Lift15Identity

noncomputable section
open Set MeasureTheory ProbabilityTheory Complex Filter
open scoped Topology
namespace Selection

def d17I (a b : ℂ) (t : ℝ) : ℂ :=
  (d17Weight t:ℂ) * gauss15Φ (t+a) * gauss15Φ (t+b)

def d17G (a b : ℂ) : ℂ := ∫ t, d17I a b t

def d17Charge (a b : ℂ) : ℝ := (a.im^2+b.im^2)/2

theorem d17_cont (a b : ℂ) : Continuous (d17I a b) := by
  have hl : Continuous millsL := continuous_iff_continuousAt.mpr
    fun t => (millsL_deriv t).continuousAt
  have hw : Continuous d17Weight :=
    (continuous_iff_continuousAt.mpr (fun t => (standardPDF_deriv t).continuousAt)).mul hl
  exact (((continuous_ofReal.comp hw).mul
    (gauss15_cdf_cont.comp (continuous_ofReal.add continuous_const))).mul
    (gauss15_cdf_cont.comp (continuous_ofReal.add continuous_const)))

theorem d17_point (a b : ℂ) (t : ℝ) :
    ‖d17I a b t‖ ≤ Real.exp (d17Charge a b) *
      (d17Weight t * gaussianPhi (t+a.re) * gaussianPhi (t+b.re)) := by
  have h (z : ℂ) : ‖gauss15Φ (t+z)‖ ≤ gaussianPhi (t+z.re)*Real.exp (z.im^2/2) := by
    simpa only [add_re,ofReal_re,add_im,ofReal_im,zero_add] using gauss15_tilt (t+z)
  rw [d17I,norm_mul,norm_mul,norm_real,Real.norm_eq_abs,_root_.abs_of_nonneg (d17_weight_nonneg t)]
  refine (mul_le_mul (mul_le_mul_of_nonneg_left (h a) (d17_weight_nonneg t))
    (h b) (norm_nonneg _) (mul_nonneg (d17_weight_nonneg t)
      (mul_nonneg (gaussianPhi_pos _).le (Real.exp_pos _).le))).trans_eq ?_
  rw [d17Charge,add_div,Real.exp_add]
  ring

theorem d17_major (a b : ℂ) (t : ℝ) :
    ‖d17I a b t‖ ≤ Real.exp (d17Charge a b)*d17Weight t := by
  refine (d17_point a b t).trans (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le)
  rw [mul_assoc]
  exact mul_le_of_le_one_right (d17_weight_nonneg _)
    (mul_le_one₀ (gaussianPhi_le_one _) (gaussianPhi_pos _).le (gaussianPhi_le_one _))

theorem d17_tilt (a b : ℂ) :
    ‖d17G a b‖ ≤ Real.exp (d17Charge a b)*d17g a.re b.re := by
  have hi := (d17_g_int a.re b.re).const_mul (Real.exp (d17Charge a b))
  have he := norm_integral_le_of_norm_le hi (ae_of_all _ (d17_point a b))
  rw [integral_mul_left] at he
  exact he

theorem d17_g_real (a b : ℝ) : d17G a b = (d17g a b:ℂ) := by
  unfold d17G d17g
  rw [←integral_complex_ofReal]
  apply integral_congr_ae
  filter_upwards with t
  simp only [d17I,←ofReal_add,gauss15_cdf_real,ofReal_mul]

theorem d17_cswap (a b : ℂ) : d17G a b = d17G b a := by
  unfold d17G
  apply integral_congr_ae
  filter_upwards with t
  exact mul_right_comm _ _ _

end Selection