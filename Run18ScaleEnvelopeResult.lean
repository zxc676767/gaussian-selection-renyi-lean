import Run18ScaleEnvelopeShift
import Pg9Integral

/-! A fixed nonzero shift speed gives a sixth-order bound with a Gaussian-integrable envelope for the density and its first derivative. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

open ProbabilityTheory MeasureTheory
variable {a b x t : ℝ}

theorem scaleenvelope18_int :
    Integrable (fun t : ℝ => gaussianPDFReal 0 1 t * (1+t^6)) := by
  simpa only [mul_add,mul_one,pow_zero,Pi.add_apply] using (pg9_normal 0).add (pg9_normal 6)

theorem scaleenvelope18_result (ha : a ≠ 0) :
    ∃ M : ℝ, 0 < M ∧ Integrable (fun t : ℝ => gaussianPDFReal 0 1 t * (M * (1+t^6))) ∧
      ∀ t d : ℝ, d^6 * ((1 + |t+a*d|) * gaussianPDFReal 0 1 (t+a*d)) ≤ M * (1+t^6) := by
  let M := 128 * scaleenvelope18M / |a|^6
  have hp := scaleenvelope18_pos
  have hn : 0 < |a|^6 := by positivity
  refine ⟨M,by unfold M; positivity,?_,?_⟩
  · apply (scaleenvelope18_int.const_mul M).congr
    filter_upwards with t
    ring
  intro t d
  unfold M
  rw [div_mul_eq_mul_div,le_div_iff₀ hn,mul_comm _ (|a|^6)]
  exact scaleenvelope18_shift a t d

end Selection
