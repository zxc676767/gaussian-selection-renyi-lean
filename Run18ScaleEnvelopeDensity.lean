import MillsBase
import Mathlib.Tactic

/-! A uniform eighth-moment envelope for the standard Gaussian density. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

open ProbabilityTheory MeasureTheory
variable {a b x t : ℝ}

def scaleenvelope18M := 385 * (Real.sqrt (2*π))⁻¹

theorem scaleenvelope18_pos : 0 < scaleenvelope18M := by
  unfold scaleenvelope18M
  positivity

theorem scaleenvelope18_density (x : ℝ) :
    (1 + |x|^8) * gaussianPDFReal 0 1 x ≤ scaleenvelope18M := by
  have ht : 0 ≤ x^2/2 := by positivity
  have hb := Real.pow_div_factorial_le_exp (x^2/2) ht 4
  norm_num [Nat.factorial] at hb
  have h : 1 + |x|^8 ≤ 385 * Real.exp (x^2/2) := by
    rw [Even.pow_abs (by decide : Even 8)]
    linarith [Real.one_le_exp ht]
  have hp : 0 ≤ (Real.sqrt (2*π))⁻¹ := by positivity
  simp only [gaussianPDFReal,NNReal.coe_one,mul_one,sub_zero,neg_div,Real.exp_neg,
    scaleenvelope18M]
  rw [← mul_assoc,← div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _)]
  calc
    _ ≤ 385 * Real.exp (x^2/2) * (Real.sqrt (2*π))⁻¹ := mul_le_mul_of_nonneg_right h hp
    _ = _ := by ring

end Selection
