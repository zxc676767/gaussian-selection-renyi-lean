import Run18ValleyContact

/-! Below the terminal height the first obstruction may be an
unattained infimum. At that height the weak band resolves ties. -/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology
namespace Selection

open scoped Classical

def valley18Gate (n : ℕ) : ℝ :=
  if valley18Level n < valley18End n then valley18Level n
  else if Jump18Test false (n+1) (valley18End n) then 2 else valley18End n

variable {n : ℕ} {c : ℝ}

theorem valley18_gate (hn : 2 ≤ n) (hc : c ≤ 2) :
    c ≤ valley18Gate n ↔
      Anchor18Rise n c ∧ (relay18End n < c → Anchor18Contact n) := by
  have he := valley18_end (by omega : 0 < n)
  have hr := valley18_rise (n := n) hc
  rw [valley18Gate]
  split_ifs with hl hj
  · rw [he] at hl
    constructor
    · intro h
      exact ⟨hr.mpr ((min_le_left _ _).trans h),fun h' => False.elim
        ((h.trans_lt hl).asymm h')⟩
    intro h
    exact (min_le_iff.mp (hr.mp h.1)).resolve_right hl.not_le
  · rw [he] at hl
    have h := hr.mpr ((min_le_right _ _).trans (le_of_not_gt hl))
    exact iff_of_true hc ⟨h,fun hh => (valley18_contact hn hh h).mpr hj⟩
  rw [he] at hl ⊢
  have h := hr.mpr ((min_le_right _ _).trans (le_of_not_gt hl))
  constructor
  · intro hh
    exact ⟨h,fun h' => False.elim (h'.not_le hh)⟩
  intro hh
  exact le_of_not_gt fun h' => hj ((valley18_contact hn h' h).mp (hh.2 h'))

end Selection
