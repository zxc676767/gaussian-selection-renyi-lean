import Mathlib.Probability.Distributions.Gaussian
import Mathlib.Tactic.Ring

/-! Completing the square for the difference of two independent normals. -/
noncomputable section
open Real MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
namespace Selection

theorem mix18_square (x y : ℝ) :
    gaussianPDF 0 1 y * gaussianPDF 0 1 (x+y) =
      gaussianPDF 0 2 x * gaussianPDF (-x/2) (1/2) y := by
  unfold gaussianPDF
  rw [←ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _),
    ←ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _)]
  congr 1
  unfold gaussianPDFReal
  push_cast
  conv_lhs => rw [mul_mul_mul_comm]
  conv_rhs => rw [mul_mul_mul_comm]
  rw [←Real.exp_add,←Real.exp_add,
    ←mul_inv,←mul_inv,←Real.sqrt_mul (by positivity),←Real.sqrt_mul (by positivity)]
  have he : (2*π*1)*(2*π*1) = (2*π*2)*(2*π*(1/2)) := by ring
  rw [he]
  congr 2
  ring

theorem mix18_density (x : ℝ) :
    (∫⁻ y, gaussianPDF 0 1 y * gaussianPDF 0 1 (x+y)) = gaussianPDF 0 2 x := by
  simp_rw [mix18_square]
  rw [lintegral_const_mul _ (measurable_gaussianPDF _ _),
    lintegral_gaussianPDF_eq_one _ (by norm_num : (1/2:ℝ≥0) ≠ 0),mul_one]

end Selection
