import Run18TerminalBound
import Run18TerminalSign

/-! The single-level difference is strictly positive beyond the cutoff,
including at its left order endpoint. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection


variable {a b : ℝ} {n : ℕ}

theorem terminal18_tail (hb : 0 < b) (ha : b ≤ a) (hn : terminal18Cap b ≤ n) :
    0 < terminal18Delta n (1+a) := by
  have h3 := (terminal18_cap b).trans hn
  letI : NeZero n := ⟨by omega⟩
  have hp : 0 < a := hb.trans_le ha
  have hα : 1 < 1+a := by linarith only [hp]
  have hlim := (terminal18_bound hb ha).trans hn
  by_contra! hh
  have hw := (terminal18_added hα h3).mp hh
  have he := (atlas18_dichotomy hp hlim hw).2
  rw [exp_log (Nat.cast_pos.mpr (NeZero.pos n)),Nat.ceil_natCast] at he
  omega

theorem terminal18_below (hb : 0 < b) (hn : terminal18Cap b ≤ n) :
    relay18End n < 1+b := by
  have h3 := (terminal18_cap b).trans hn
  letI : NeZero n := ⟨by omega⟩
  exact (terminal18_signs (show 1 < 1+b by linarith only [hb]) h3).2.2.mp
    (terminal18_tail hb le_rfl hn)

end Selection
