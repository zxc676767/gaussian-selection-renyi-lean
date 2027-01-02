import Run18ScaleShiftSlope

/-! Extract separate derivative bounds from the Gaussian envelope. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

open ProbabilityTheory MeasureTheory
variable {a b x t : ℝ}

theorem scaleshift18_slope (a t d : ℝ) :
    |deriv (scaleshift18F a t) d| ≤ scaleenvelope18M * |a| := by
  rw [(scaleshift18_first a t d).deriv,abs_mul,
    abs_of_pos (gaussianPDFReal_pos _ _ _ one_ne_zero)]
  exact mul_le_mul_of_nonneg_right (scaleenvelope18_plain _) (abs_nonneg _)

theorem scaleshift18_bound (a t d M : ℝ)
    (h : d^6 * ((1 + |t+a*d|) * gaussianPDFReal 0 1 (t+a*d)) ≤ M * (1+t^6)) :
    d^6 * |deriv (scaleshift18F a t) d| ≤ M * |a| * (1+t^6) ∧
    d^6 * |deriv (deriv (scaleshift18F a t)) d| ≤ M * |a| * |a| * (1+t^6) := by
  have hp := (gaussianPDFReal_pos 0 1 (t+a*d) one_ne_zero).le
  have h₁ : d^6 * gaussianPDFReal 0 1 (t+a*d) ≤ M * (1+t^6) := by
    exact (mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hp
      (le_add_of_nonneg_right (abs_nonneg _))) (by positivity)).trans h
  have h₂ : d^6 * (|t+a*d| * gaussianPDFReal 0 1 (t+a*d)) ≤ M * (1+t^6) :=
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_left zero_le_one) hp) (by positivity)).trans h
  constructor
  · rw [(scaleshift18_first a t d).deriv,abs_mul,abs_of_nonneg hp,← mul_assoc,mul_right_comm M]
    exact mul_le_mul_of_nonneg_right h₁ (abs_nonneg _)
  rw [(scaleshift18_second a t d).deriv]
  simp only [abs_mul,abs_neg,abs_of_nonneg hp]
  convert mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right h₂ (abs_nonneg a)) (abs_nonneg a) using 1 <;> ring

end Selection
