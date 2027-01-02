import Run18ScaleEvalLinear
import Run18ScaleEvalBound
import Run18ScaleJetBase

/-! The Gaussian integral inherits sixth-order bounds on its first two radial derivatives. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

open ProbabilityTheory MeasureTheory
variable {a b x t : ℝ}

def ScaleRate18 (p : ℝ → ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ d : ℝ,
    d^6 * |deriv p d| ≤ C ∧ d^6 * |deriv (deriv p) d| ≤ C

theorem scaleeval18_transfer {f : ℝ → Upper17Space} {A : ℝ} (hf : ∀ x, AnalyticAt ℝ f x)
    (hj : ScaleJet18 (fun t d => (f d t).re) A) :
    ScaleRate18 ((upper17Eval (pg9_normal 0)) ∘ f) := by
  let L (t : ℝ) : Upper17Space →L[ℝ] ℝ :=
    Complex.reCLM.comp (BoundedContinuousFunction.evalCLM ℝ t)
  refine ⟨_,scaleeval18_nonneg hj.pos,?_⟩
  intro d
  rw [scaleeval18_second hf,scaleeval18_deriv hf]
  constructor
  · apply scaleeval18_bound
    intro t
    have h := hj.first t d
    change d^6 * |deriv (L t ∘ f) d| ≤ _ at h
    rw [scaleeval18_deriv hf] at h
    exact h
  apply scaleeval18_bound
  intro t
  have h := hj.second t d
  change d^6 * |deriv (deriv (L t ∘ f)) d| ≤ _ at h
  rw [scaleeval18_second hf] at h
  exact h

end Selection
