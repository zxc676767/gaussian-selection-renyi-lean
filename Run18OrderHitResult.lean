import Run18OrderHitIntegral

/-! A double integral is positive exactly when a direct transition in the specified set occurs at some order in the closed interval. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

open MeasureTheory
variable {x y a b c s t : ℝ} {i j r : ℕ} {E : Set (ℕ × ℕ)}
variable [NeZero n]

theorem orderhit18_result (ha : 0 < a) :
    0 < orderhit18Double n E a c ↔ ∃ b ∈ Icc a c, OrderHit18Transition n E b := by
  rw [orderhit18_integral ha,orderhit18_positive ha]

end Selection
