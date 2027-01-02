import Upper17Integrate
import Run18PhaseLogRatio

/-! Taking radial derivatives twice commutes with every continuous linear observation of the analytic function-valued family. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

open ProbabilityTheory MeasureTheory
variable {a b x t : ℝ}

variable {f : ℝ → Upper17Space}

theorem scaleeval18_deriv (hf : ∀ x, AnalyticAt ℝ f x) (L : Upper17Space →L[ℝ] ℝ) :
    deriv (L ∘ f) = (L ∘ deriv f) := by
  funext x
  exact (L.hasFDerivAt.comp_hasDerivAt x (hf x).differentiableAt.hasDerivAt).deriv

theorem scaleeval18_second (hf : ∀ x, AnalyticAt ℝ f x) (L : Upper17Space →L[ℝ] ℝ) :
    deriv (deriv (L ∘ f)) = (L ∘ deriv (deriv f)) := by
  have hd (x : ℝ) : AnalyticAt ℝ (deriv f) x :=
    ((ContinuousLinearMap.apply ℝ Upper17Space (1 : ℝ)).analyticAt (fderiv ℝ f x)).comp
      (hf x).fderiv
  rw [scaleeval18_deriv hf,scaleeval18_deriv hd]

end Selection
