import MomentZoneReference
import TiltHull

/-! A single staircase update does not require any smoothness at the jump. -/
noncomputable section
namespace Selection

def gridLift (r : ℝ → ℝ) (v L t : ℝ) := if v ≤ t then max (r t) L else r t

theorem gridLift_rate {r : ℝ → ℝ} {v L : ℝ} (hr : MomentZoneRate r) (hL : L ≤ tiltEnv v) :
    MomentZoneRate (gridLift r v L) := by
  refine ⟨?_,?_,?_⟩
  · intro a b hab
    unfold gridLift
    by_cases h : v ≤ a
    · rw [if_pos h,if_pos (h.trans hab)]
      exact max_le_max (hr.1 hab) le_rfl
    rw [if_neg h]
    split
    · exact le_max_of_le_left (hr.1 hab)
    exact hr.1 hab
  · intro t
    unfold gridLift
    split
    · exact le_max_of_le_left (hr.2.1 t)
    exact hr.2.1 t
  intro t
  unfold gridLift
  split
  · rename_i h
    exact max_le (hr.2.2 t) (hL.trans (tiltEnv_mono h))
  exact hr.2.2 t

theorem gridRate_three : MomentZoneRate (fun _ => 3) :=
  ⟨monotone_const,fun _ => le_rfl,tiltEnv_three⟩

end Selection
