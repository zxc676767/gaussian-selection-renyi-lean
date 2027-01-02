import Run18PhaseArcBounds
import Run18PhaseLogRatio

/-! The negative derivative of the phase is the real zero-counting kernel away from zeros. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

variable {F g : ℝ → ℝ} {a b c x : ℝ}

theorem phasearc18_diff (ha : AnalyticAt ℝ F x) (hx : F x ≠ 0) :
    HasDerivAt (phasearc18Theta F) (-phasearc18R F x) x := by
  have hd := (((phaselog18_deriv ha).differentiableAt.hasDerivAt.div
    ha.differentiableAt.hasDerivAt hx).arctan.div_const π)
  convert hd using 1
  unfold phasearc18R
  have hs : 0 < F x ^ 2 + deriv F x ^ 2 :=
    add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hx) (sq_nonneg _)
  have ht : 0 < 1 + (deriv F x / F x)^2 :=
    add_pos_of_pos_of_nonneg one_pos (sq_nonneg _)
  field_simp [hs.ne',ht.ne',Real.pi_ne_zero]
  ring

end Selection
