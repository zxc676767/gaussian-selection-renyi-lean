import ScoreIntegralPositive
import Mathlib.Analysis.Calculus.ParametricIntegral

/-! An integrable majorant uniform in a unit interval of shifts.
Shift the product K rather than differentiate the reciprocal CDF. -/
noncomputable section
open MeasureTheory ProbabilityTheory Real Set
namespace Selection

def scoreNormalConst := 1 / √(2 * Real.pi)

theorem scoreNormalConst_pos : 0 < scoreNormalConst := by
  unfold scoreNormalConst
  positivity

theorem scoreNormal_identity (x : ℝ) :
    gaussianPDFReal 0 1 x = scoreNormalConst * exp (-(x^2) / 2) := by
  simp [gaussianPDFReal, scoreNormalConst]

theorem scoreNormal_le (x : ℝ) : gaussianPDFReal 0 1 x ≤ scoreNormalConst := by
  rw [scoreNormal_identity]
  exact mul_le_of_le_one_right scoreNormalConst_pos.le (exp_le_one_iff.mpr (by nlinarith))

theorem scoreNormal_exp_le (x : ℝ) :
    gaussianPDFReal 0 1 x ≤ scoreNormalConst * exp (2*x + 2) := by
  rw [scoreNormal_identity]
  apply mul_le_mul_of_nonneg_left _ scoreNormalConst_pos.le
  exact exp_le_exp.mpr (by nlinarith [sq_nonneg (x + 2)])

def scoreMajorant (a t : ℝ) : ℝ :=
  if t ≤ 0 then (scoreNormalConst * exp (2*a + 5/2)) * exp t
  else scoreNormalConst * (gaussianPDFReal 0 1 t / gaussianPhi 0)

theorem scoreMajorant_integrable (a : ℝ) : Integrable (scoreMajorant a) := by
  have hl : IntegrableOn (scoreMajorant a) (Iic 0) := by
    have hf := (integrableOn_exp_Iic 0).const_mul (scoreNormalConst * exp (2*a + 5/2))
    apply Integrable.congr hf
    filter_upwards [ae_restrict_mem measurableSet_Iic] with t ht
    exact (if_pos (show t ≤ 0 from ht)).symm
  have hr : IntegrableOn (scoreMajorant a) (Ioi 0) := by
    have hf : Integrable (fun t => scoreNormalConst * (gaussianPDFReal 0 1 t / gaussianPhi 0)) :=
      ((integrable_gaussianPDFReal 0 1).div_const _).const_mul _
    apply Integrable.congr hf.integrableOn
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact (if_neg (not_le_of_gt (show 0 < t from ht))).symm
  have h := hl.union hr
  rwa [Iic_union_Ioi, integrableOn_univ] at h

theorem scoreOmega_pos (t : ℝ) : 0 < gaussianOmega t :=
  div_pos (gaussianPDFReal_pos _ _ _ one_ne_zero) (gaussianPhi_pos t)

theorem scoreMajorant_bound (a b t : ℝ) (hab : b ≤ a) :
    gaussianPDFReal 0 1 (t+b) * gaussianOmega t ≤ scoreMajorant a t := by
  by_cases ht : t ≤ 0
  · rw [scoreMajorant, if_pos ht]
    apply (mul_le_mul (scoreNormal_exp_le (t+b)) (gaussianOmega_left ht)
      (scoreOmega_pos t).le (mul_nonneg scoreNormalConst_pos.le (exp_pos _).le)).trans
    rw [mul_assoc, mul_assoc, ← Real.exp_add, ← Real.exp_add]
    apply mul_le_mul_of_nonneg_left _ scoreNormalConst_pos.le
    exact exp_le_exp.mpr (by linarith)
  rw [scoreMajorant, if_neg ht]
  apply mul_le_mul (scoreNormal_le _) _ (scoreOmega_pos t).le scoreNormalConst_pos.le
  exact div_le_div_of_nonneg_left (gaussianPDFReal_nonneg _ _ _) (gaussianPhi_pos _)
    (gaussianPhi_mono (le_of_not_ge ht))

end Selection
