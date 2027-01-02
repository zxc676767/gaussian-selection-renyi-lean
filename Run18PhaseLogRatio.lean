import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Tactic

/-! The reciprocal of the logarithmic derivative is a linear factor times an analytic, locally positive function. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

variable {F g : ℝ → ℝ} {a b c x : ℝ}

theorem phaselog18_deriv (hg : AnalyticAt ℝ g a) : AnalyticAt ℝ (deriv g) a :=
  ((ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).analyticAt (fderiv ℝ g a)).comp hg.fderiv

def phaselog18D (k : ℕ) (a : ℝ) (g : ℝ → ℝ) (x : ℝ) :=
  ((k+1 : ℕ) : ℝ) * g x + (x-a) * deriv g x

def phaselog18Q (k : ℕ) (a : ℝ) (g : ℝ → ℝ) (x : ℝ) :=
  g x / phaselog18D k a g x

theorem phaselog18_ratio (hg : AnalyticAt ℝ g a) (hne : g a ≠ 0) (k : ℕ) :
    AnalyticAt ℝ (phaselog18Q k a g) a ∧
    phaselog18Q k a g a = ((k+1 : ℕ) : ℝ)⁻¹ := by
  have hd : AnalyticAt ℝ (phaselog18D k a g) a :=
    (analyticAt_const.mul hg).add
      ((analyticAt_id.sub analyticAt_const).mul (phaselog18_deriv hg))
  have hc : phaselog18D k a g a ≠ 0 := by
    rw [phaselog18D,sub_self,zero_mul,add_zero]
    exact mul_ne_zero (by positivity) hne
  refine ⟨hg.div hd hc,?_⟩
  rw [phaselog18Q,phaselog18D,sub_self,zero_mul,add_zero]
  field_simp
  ring

end Selection
