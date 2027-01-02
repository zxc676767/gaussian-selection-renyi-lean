import Run18RungWin

/-! No skipped count and no triple tie in the limiting comparison. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection


variable {d j k r s : ℕ} {x m : ℝ}

theorem rung18_adjacent (hm : 0 < m) (hr : Rung18Win d m r)
    (hs : Rung18Win d m s) (h : r < s) : s = r+1 ∧ m = rung18Next r := by
  have hp : 0 < r := hr.1.1
  have hu := ((rung18_win hm hp hr.1.2).mp hr).2 (h.trans_le hs.1.2)
  have hl := ((rung18_win hm hs.1.1 hs.1.2).mp hs).1 (by omega)
  have he : s = r+1 := by
    by_contra he
    exact (rung18_step hp (show r < s-1 by omega)).not_le (hl.trans hu)
  rw [he,Nat.add_sub_cancel] at hl
  exact ⟨he,le_antisymm hu hl⟩

theorem rung18_next (hm : 0 < m) (hr : Rung18Win d m r)
    (hs : r < d) (he : m = rung18Next r) : Rung18Win d m (r+1) := by
  refine ⟨⟨Nat.succ_pos _,hs⟩,?_⟩
  intro j hj
  exact ((rung18_tie hm hr.1.1 (Nat.lt_succ_self r)).mpr he).symm.trans_le (hr.2 j hj)

end Selection
