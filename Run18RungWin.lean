import Run18RungCompare
import Run18RungOrder

/-! Only neighbors are needed, even at the endpoints. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection


variable {d j k r s : ℕ} {x m : ℝ}

theorem rung18_win (hm : 0 < m) (hr : 0 < r) (hd : r ≤ d) :
    Rung18Win d m r ↔
      (1 < r → rung18Next (r-1) ≤ m) ∧ (r < d → m ≤ rung18Next r) := by
  constructor
  · intro h
    constructor
    · intro hl
      have hp := (rung18_right hm (show 0 < r-1 by omega) (show r-1 < r by omega)).mp
        (h.2 (r-1) ⟨by omega,by omega⟩)
      simpa only [rung18Next,Nat.sub_add_cancel (by omega : 1 ≤ r)] using hp
    intro hu
    exact (rung18_left hm hr (Nat.lt_succ_self r)).mp (h.2 (r+1) ⟨by omega,hu⟩)
  rintro ⟨hl,hu⟩
  refine ⟨⟨hr,hd⟩,?_⟩
  rintro j ⟨hj,hj'⟩
  rcases lt_trichotomy j r with h|h|h
  · have ht := hl (by omega)
    rw [rung18Next,Nat.sub_add_cancel (by omega : 1 ≤ r)] at ht
    apply (rung18_right hm hj h).mpr
    rw [rung18_swap j]
    rw [rung18_swap (r-1)] at ht
    exact ((rung18_increase hr).monotone (by omega : j ≤ r-1)).trans ht
  · exact le_of_eq (congrArg (rung18P m) h.symm)
  exact (rung18_left hm hr h).mpr ((hu (by omega)).trans
    ((rung18_increase hr).monotone (show r+1 ≤ j from h)))

end Selection
