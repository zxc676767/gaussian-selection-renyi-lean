import Run18LabelOrbitSize
import Run18PivotRowsResult

/-! For every multiplicity triple the bounded moment rule counts all labelled optimal laws, with zero for inactive rows. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

variable {upper : Bool} {p : Fin n → ℝ} [NeZero n]

def labelorbit18Classes (upper : Bool) (n k l m : ℕ) (α h : ℝ) :=
  ⌊pivotrows18Count upper n k l m α h⌋₊

def labelorbit18Count (upper : Bool) (n k l m : ℕ) (α h : ℝ) :=
  labelorbit18Classes upper n k l m α h * labelblock18Ways n k l m

theorem labelorbit18_empty (ha : 1 < α) (hh : h ∈ Icc 0 (log n))
    (hs : ¬ Orbit11Strip upper n k l m h) :
    labelorbit18Row upper n k l m α h = ∅ := by
  apply Finset.eq_empty_iff_forall_not_mem.mpr
  intro p hp
  have hh' := (pivotrows18_result ha hh upper k l m).mpr
    ⟨p,(labelorbit18_mem ha hh).mp hp⟩
  rw [pivotrows18_empty ha hs] at hh'
  exact lt_irrefl _ hh'

theorem labelorbit18_result (ha : 1 < α) (hh : h ∈ Icc 0 (log n))
    (upper : Bool) (k l m : ℕ) :
    labelorbit18Count upper n k l m α h = (labelorbit18Row upper n k l m α h).card := by
  rw [labelorbit18Count,labelorbit18Classes]
  by_cases hs : Orbit11Strip upper n k l m h
  · rw [pivotrows18_angles ha hh hs,Nat.floor_natCast,labelorbit18_size ha hh hs]
  rw [pivotrows18_empty ha hs,labelorbit18_empty ha hh hs]
  simp

end Selection
