import ScoreIntegralPositive
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral

/-! Closed forms for the standard Gaussian integrals at three equal labels. -/
noncomputable section
open MeasureTheory ProbabilityTheory Real Set
namespace Selection

theorem triad_pdf_even (x : ℝ) : gaussianPDFReal 0 1 (-x) = gaussianPDFReal 0 1 x := by
  simp only [gaussianPDFReal, sub_zero, neg_sq]

theorem triad_pdf_sq (x : ℝ) :
    (gaussianPDFReal 0 1 x)^2 = (√(2*π))⁻¹ ^ 2 * exp (-(1 : ℝ) * x^2) := by
  simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero, mul_pow]
  rw [sq (exp _), ← exp_add]
  ring_nf

theorem triad_pdf_cube (x : ℝ) :
    (gaussianPDFReal 0 1 x)^3 = (√(2*π))⁻¹ ^ 3 * exp (-(3/2 : ℝ) * x^2) := by
  simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero, mul_pow]
  rw [pow_succ (exp _) 2, sq (exp _), ← exp_add, ← exp_add]
  ring_nf

theorem triad_pdf_sq_integrable : Integrable (fun x => (gaussianPDFReal 0 1 x)^2) := by
  simp only [triad_pdf_sq]
  exact (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1)).const_mul _

theorem triad_pdf_cube_integrable : Integrable (fun x => (gaussianPDFReal 0 1 x)^3) := by
  simp only [triad_pdf_cube]
  exact (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 3/2)).const_mul _


theorem triad_phi_add_neg (x : ℝ) : gaussianPhi x + gaussianPhi (-x) = 1 := by
  simp only [gaussianPhi_density, ← integral_Iic_eq_integral_Iio]
  rw [← integral_comp_neg_Ioi x (gaussianPDFReal 0 1)]
  simp only [triad_pdf_even]
  rw [← compl_Iic, integral_add_compl measurableSet_Iic (integrable_gaussianPDFReal 0 1),
      integral_gaussianPDFReal_eq_one 0 one_ne_zero]

theorem triad_integral_sq :
    (∫ x, (gaussianPDFReal 0 1 x)^2) = 1 / (2 * √π) := by
  simp only [triad_pdf_sq]
  rw [integral_mul_left, integral_gaussian, div_one, inv_pow, sq_sqrt (by positivity)]
  field_simp
  linarith [sq_sqrt pi_pos.le]

theorem triad_integral_cube :
    (∫ x, (gaussianPDFReal 0 1 x)^3) = 1 / (2 * π * √3) := by
  simp only [triad_pdf_cube]
  rw [integral_mul_left, integral_gaussian, show π / (3/2) = 2*π / 3 by ring,
    sqrt_div (by positivity), inv_pow, pow_succ (√(2*π)) 2, sq_sqrt (by positivity)]
  field_simp
  ring

theorem triad_mul_phi_integrable {f : ℝ → ℝ} (hf : Integrable f) :
    Integrable (fun x => f x * gaussianPhi x) := by
  have h := hf.bdd_mul (gaussianPhi_mono.measurable.aestronglyMeasurable)
    ⟨1, fun x => by rw [Real.norm_eq_abs, abs_of_pos (gaussianPhi_pos x)]
                    exact gaussianPhi_le_one x⟩
  simpa only [mul_comm] using h

theorem triad_integral_sq_Phi :
    (∫ x, (gaussianPDFReal 0 1 x)^2 * gaussianPhi x) = 1 / (4 * √π) := by
  have he := integral_neg_eq_self (fun x => (gaussianPDFReal 0 1 x)^2 * gaussianPhi x) volume
  simp only [triad_pdf_even] at he
  have hv : ∀ x, gaussianPhi (-x) = 1 - gaussianPhi x := by
    intro x
    linarith [triad_phi_add_neg x]
  simp only [hv, mul_sub, mul_one] at he
  rw [integral_sub triad_pdf_sq_integrable (triad_mul_phi_integrable triad_pdf_sq_integrable),
      triad_integral_sq] at he
  rw [show (1 / (4 * √π)) = 1 / (2 * √π) / 2 by ring]
  linarith

end Selection
