import Gauss15Tilt
import Min12Level
import Mathlib.Analysis.Complex.Liouville

noncomputable section
open Real ProbabilityTheory MeasureTheory
namespace Selection

def lift15Major (L t : ℝ) := exp (L^2/2)*
  (gaussianPDFReal 0 1 (t-L)+gaussianPDFReal 0 1 (t+L))

theorem lift15_major_int (L : ℝ) : Integrable (lift15Major L) :=
  (((integrable_gaussianPDFReal 0 1).comp_sub_right L).add
    ((integrable_gaussianPDFReal 0 1).comp_add_right L)).const_mul _

theorem lift15_major (t r L : ℝ) (hr : |r| ≤ L) :
    gaussianPDFReal 0 1 t * exp (t*r) ≤ lift15Major L t := by
  have he (s : ℝ) : gaussianPDFReal 0 1 t * exp (t*s) =
      exp (s^2/2)*gaussianPDFReal 0 1 (t-s) := by
    rw [scoreNormal_identity,scoreNormal_identity,mul_assoc,←exp_add,
      mul_left_comm (exp _) scoreNormalConst,←exp_add]
    congr 2
    ring
  rcases le_total 0 t with ht|ht
  · have hh := mul_le_mul_of_nonneg_left (exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left (abs_le.mp hr).2 ht)) (gaussianPDFReal_nonneg 0 1 t)
    rw [he L] at hh
    unfold lift15Major
    exact hh.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right
      (gaussianPDFReal_nonneg _ _ _)) (exp_pos _).le)
  have hh := mul_le_mul_of_nonneg_left (exp_le_exp.mpr
    (mul_le_mul_of_nonpos_left (abs_le.mp hr).1 ht)) (gaussianPDFReal_nonneg 0 1 t)
  rw [he (-L),neg_sq,sub_neg_eq_add] at hh
  unfold lift15Major
  exact hh.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left
    (gaussianPDFReal_nonneg _ _ _)) (exp_pos _).le)

def lift15Arg (q x : ℝ) (z : ℂ) (t : ℝ) := ((t+x:ℝ):ℂ) - q*z

theorem lift15_cdf (q x t : ℝ) {z : ℂ} {R : ℝ} (hz : ‖z‖ ≤ R) :
    ‖gauss15Φ (lift15Arg q x z t)‖ ≤ exp ((|q| *R)^2/2) := by
  have hi : (lift15Arg q x z t).im = -(q*z.im) := by simp [lift15Arg]
  refine (gauss15_tilt _).trans ?_
  rw [hi,neg_sq]
  have he : |q*z.im| ≤ |q| *R := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left ((Complex.abs_im_le_abs z).trans hz) (abs_nonneg _)
  refine (mul_le_of_le_one_left (exp_pos _).le (gaussianPhi_le_one _)).trans
    (exp_le_exp.mpr (div_le_div_of_nonneg_right ?_ (by norm_num)))
  simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) he 2

end Selection