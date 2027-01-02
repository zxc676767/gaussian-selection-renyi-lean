import Run18ScaleEnvelopePoly
import Run18ScaleEnvelopeDensity

/-! A sixth-power tail estimate uniform in the integration variable, with a polynomial Gaussian majorant. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

open ProbabilityTheory MeasureTheory
variable {a b x t : ℝ}

theorem scaleenvelope18_plain (x : ℝ) :
    gaussianPDFReal 0 1 x ≤ scaleenvelope18M := by
  have h := gaussianPDFReal_pos 0 1 x one_ne_zero
  exact le_trans (le_mul_of_one_le_left h.le (le_add_of_nonneg_right (by positivity)))
    (scaleenvelope18_density x)

theorem scaleenvelope18_shift (a t d : ℝ) :
    |a|^6 * (d^6 * ((1 + |t+a*d|) * gaussianPDFReal 0 1 (t+a*d))) ≤
      128 * scaleenvelope18M * (1+t^6) := by
  let x := t+a*d
  have he : |x-t|^6 = |a|^6 * d^6 := by
    rw [show x-t = a*d by unfold x; ring,abs_mul,mul_pow,Even.pow_abs (by decide : Even 6) d]
  have hp := scaleenvelope18_poly x t
  rw [he] at hp
  calc
    _ = |a|^6 * d^6 * (1+|x|) * gaussianPDFReal 0 1 x := by
      unfold x
      ring
    _ ≤ 128 * (1+t^6) * (1+|x|^8) * gaussianPDFReal 0 1 x :=
      mul_le_mul_of_nonneg_right hp (gaussianPDFReal_pos 0 1 x one_ne_zero).le
    _ = 128 * (1+t^6) * ((1+|x|^8) * gaussianPDFReal 0 1 x) := by ring
    _ ≤ 128 * (1+t^6) * scaleenvelope18M :=
      mul_le_mul_of_nonneg_left (scaleenvelope18_density x) (by positivity)
    _ = _ := by ring

end Selection
