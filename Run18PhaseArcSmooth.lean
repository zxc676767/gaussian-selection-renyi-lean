import Run18PhaseArcBounds
import Run18PhaseLogRatio

/-! C¹ local representatives at a zero and away from the zero set. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

variable {F g : ℝ → ℝ} {a b c x : ℝ}

theorem phasearc18_rem (hg : AnalyticAt ℝ g a) :
    ContDiffAt ℝ 1 (phasearc18Rem a g) a :=
  (((contDiffAt_id.sub contDiffAt_const).mul hg.contDiffAt).arctan.neg).div_const π

theorem phasearc18_smooth (ha : AnalyticAt ℝ F x) (hx : F x ≠ 0) :
    ContDiffAt ℝ 1 (phasearc18Theta F) x :=
  (((phaselog18_deriv ha).contDiffAt.div ha.contDiffAt hx).arctan).div_const π

end Selection
