import Run18TwinJumpIndex
import Run18TwinReadResult

/-! The weighted signed jump is positive exactly for a decrease and negative exactly for an increase. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

open MeasureTheory
variable {x y a b : ℝ} {i j r : ℕ} {s : Set ℝ}
variable {right : Bool} [NeZero n]

def twinjump18D (n : ℕ) (α h : ℝ) : ℤ :=
  twinread18Index false n α h - twinread18Index true n α h

theorem twinjump18_read (ha : 1 < α) (hh : h ∈ Ioo 0 (log n)) (right : Bool) :
    twinread18Index right n α h = twinjump18J right n α h := by
  obtain ⟨i,_,_,he,hv⟩ := twinread18_index ha hh right
  rw [hv,twinjump18J,he,csInf_singleton]

theorem twinjump18_formula (ha : 1 < α) (hh : h ∈ Ioo 0 (log n)) :
    twinjump18D n α h =
      (twinjump18J false n α h:ℤ) - (twinjump18J true n α h:ℤ) := by
  rw [twinjump18D,twinjump18_read ha hh,twinjump18_read ha hh]

theorem twinjump18_result (ha : 1 < α) (hh : h ∈ Ioo 0 (log n)) :
    (0 < twinjump18D n α h ↔ twinjump18J true n α h < twinjump18J false n α h) ∧
    (twinjump18D n α h < 0 ↔ twinjump18J false n α h < twinjump18J true n α h) ∧
    (twinjump18D n α h ≠ 0 ↔ h ∈ twinjump18E n α) := by
  rw [twinjump18_formula ha hh]
  simp only [twinjump18E,mem_setOf_eq,hh,true_and]
  omega

end Selection
