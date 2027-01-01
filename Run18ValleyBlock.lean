import Run18ValleyHeight

/-! The run-start obstruction, in terms of integral heights.
The value two disables a test on the order range of interest. -/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology
namespace Selection

open scoped Classical

def Valley18Block (n : ℕ) : Prop :=
  n = 2 ∨ valley18Top n < valley18End (n-1) ∨
    valley18Top n = valley18End (n-1) ∧ valley18End n < valley18Top n

def valley18Barrier (n : ℕ) : ℝ := if Valley18Block n then valley18Top n else 2

variable {n : ℕ} {c : ℝ}

theorem valley18_block (hn : 2 ≤ n) :
    Valley18Block n ↔ Anchor18Block n := by
  rw [Valley18Block,Anchor18Block,(valley18_top hn).1,
    valley18_end (by omega : 0 < n-1),valley18_end (by omega : 0 < n)]

theorem valley18_barrier (hn : 2 ≤ n) (hc : c ≤ 2) :
    c ≤ valley18Barrier n ↔ (Anchor18Block n → c ≤ 1+envelope18Peak n) := by
  rw [valley18Barrier,← valley18_block hn,(valley18_top hn).1]
  split_ifs with h
  · exact (imp_iff_right h).symm
  exact iff_of_true hc (fun h' => False.elim (h h'))

end Selection
