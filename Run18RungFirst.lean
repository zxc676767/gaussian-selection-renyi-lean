import Run18RungRoot
import Run18RungWin

/-! The first winning count is the truncated upper integer part
of the positive root. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection


variable {d j k r s : ℕ} {x m : ℝ}

theorem rung18_index_le (hm : 0 < m) (hr : r < d) :
    rung18Index d m ≤ r ↔ m ≤ rung18Next r := by
  rw [rung18Index,min_le_iff,Nat.ceil_le,rung18_test hm]
  exact or_iff_right hr.not_le

theorem rung18_first (hd : 0 < d) (hm : 0 < m) :
    Rung18Win d m (rung18Index d m) := by
  have hp : 0 < rung18Index d m :=
    lt_min hd (Nat.ceil_pos.mpr (rung18_pos hm))
  have hu : rung18Index d m ≤ d := min_le_left _ _
  apply (rung18_win hm hp hu).mpr
  refine ⟨fun _ => ?_,fun h => (rung18_index_le hm h).mp le_rfl⟩
  have hl : rung18Index d m-1 < rung18Index d m := by omega
  exact le_of_lt (lt_of_not_ge fun he =>
    hl.not_le ((rung18_index_le hm (hl.trans_le hu)).mpr he))

theorem Rung18Win.first_le (h : Rung18Win d m r) (hm : 0 < m) :
    rung18Index d m ≤ r := by
  rcases h.1.2.eq_or_lt with e|he
  · exact (min_le_left d _).trans_eq e.symm
  exact (rung18_index_le hm he).mpr (((rung18_win hm h.1.1 h.1.2).mp h).2 he)

end Selection
