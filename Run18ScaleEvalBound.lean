import Upper17Eval
import Run18ScaleEnvelopeResult

/-! An integrated sixth-order bound from the Gaussian majorant. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

open ProbabilityTheory MeasureTheory
variable {a b x t : ℝ}

def scaleeval18M (A : ℝ) :=
  ∫ t : ℝ, gaussianPDFReal 0 1 t * (A * (1+t^6))

theorem scaleeval18_nonneg {A : ℝ} (ha : 0 ≤ A) : 0 ≤ scaleeval18M A :=
  integral_nonneg fun t => mul_nonneg (gaussianPDFReal_pos 0 1 t one_ne_zero).le
    (mul_nonneg ha (by positivity))

theorem scaleeval18_bound (f : Upper17Space) {A : ℝ} (d : ℝ)
    (hb : ∀ t : ℝ, d^6 * |(f t).re| ≤ A * (1+t^6)) :
    d^6 * |upper17Eval (pg9_normal 0) f| ≤ scaleeval18M A := by
  have hi : Integrable (fun t : ℝ => gaussianPDFReal 0 1 t * (A * (1+t^6))) := by
    apply (scaleenvelope18_int.const_mul A).congr
    filter_upwards with t
    ring
  rw [upper17_eval,← abs_of_nonneg (show (0:ℝ) ≤ d^6 by positivity),
    ← abs_mul,← integral_mul_left,← Real.norm_eq_abs]
  apply norm_integral_le_of_norm_le hi
  filter_upwards with t
  have hp := (gaussianPDFReal_pos 0 1 t one_ne_zero).le
  simp only [Real.norm_eq_abs,abs_mul,abs_of_nonneg hp,pow_zero,mul_one]
  rw [abs_of_nonneg (show (0:ℝ) ≤ d^6 by positivity),mul_left_comm]
  exact mul_le_mul_of_nonneg_left (hb t) hp

end Selection
