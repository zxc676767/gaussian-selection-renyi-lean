import Run18PhaseArcDiff

/-! Weighting by an arbitrary differentiable function gives the trace integrand off the zeros. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

variable {F g : ℝ → ℝ} {a b c x : ℝ}

def phasecell18Weight (F g : ℝ → ℝ) (x : ℝ) :=
  g x * phasearc18R F x - deriv g x * phasearc18Theta F x

theorem phasecell18_weight {T : ℝ → ℝ} (ha : AnalyticAt ℝ F x) (hx : F x ≠ 0)
    (hg : DifferentiableAt ℝ g x) (he : T =ᶠ[𝓝 x] phasearc18Theta F) :
    HasDerivAt (fun t => g t * T t) (-(phasecell18Weight F g x)) x := by
  have hd := (phasearc18_diff ha hx).congr_of_eventuallyEq he
  have hp := hg.hasDerivAt.mul hd
  rw [he.eq_of_nhds] at hp
  convert hp using 1
  unfold phasecell18Weight
  ring

end Selection
