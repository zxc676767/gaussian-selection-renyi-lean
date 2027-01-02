import Run18ScaleMixProb
import Run18ScalePowerResult
import Run18PhaseLogRatio

/-! Powers of Gaussian product probabilities are analytic with two decaying derivatives. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

open ProbabilityTheory MeasureTheory
variable {a b x t : ℝ}

variable {p q : ℝ → ℝ} {c : ℝ}

structure ScaleSmooth18 (p : ℝ → ℝ) : Prop where
  reg : ∀ x, AnalyticAt ℝ p x
  tail : ScaleTail18 p

theorem scalemix18_result (ha : 1 < α) (k l m : ℕ) (a b c : ℝ) :
    ScaleSmooth18 (fun x => scalemix18P k l m a b c x ^ α) := by
  have h := scalemix18_analytic k l m a b c
  have hp := scalemix18_pos k l m a b c
  refine ⟨fun x => (upper17_rpow (hp x) α).comp (h x),?_⟩
  exact scalepower18_result ha (fun x => (h x).differentiableAt)
    (fun x => (phaselog18_deriv (h x)).differentiableAt) hp (scalemix18_le k l m a b c)
    (scaleeval18_result k l m a b c)

end Selection
