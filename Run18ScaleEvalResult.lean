import Run18ScaleEvalTransfer
import Run18ScaleShiftResult

/-! Uniform sixth-order decay of the two radial derivatives of Gaussian product probabilities, for all multiplicities. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

open ProbabilityTheory MeasureTheory
variable {a b x t : ℝ}

theorem scaleeval18_result (k l m : ℕ) (a b c : ℝ) :
    ScaleRate18 (fun d => upper17Eval (pg9_normal 0) (upper17Mix k l m (a*d) (b*d) (c*d))) := by
  obtain ⟨M,hM⟩ := scaleshift18_result k l m a b c
  have h (x : ℝ) : AnalyticAt ℝ (fun d => upper17Mix k l m (a*d) (b*d) (c*d)) x :=
    upper17_mix_analytic k l m (analyticAt_const.mul analyticAt_id)
      (analyticAt_const.mul analyticAt_id) (analyticAt_const.mul analyticAt_id)
  exact scaleeval18_transfer h hM

end Selection
