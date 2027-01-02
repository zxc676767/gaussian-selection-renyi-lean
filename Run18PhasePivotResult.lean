import Run18PhasePivotCount
import Run18PivotRowsSupport

/-! The support sizes computed from phase power sums agree exactly with the original Gaussian problem. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

variable {upper : Bool}

def phasepivot18Support (upper : Bool) (n : ℕ) (α h : ℝ) :=
  ((newtonrows18Keys n).filter fun b =>
    0 < phasepivot18Count upper n b.1 b.2.1 b.2.2 α h).image fun b => b.1+b.2.1+b.2.2

theorem phasepivot18_result [NeZero n] (ha : 1 < α) (hh : h ∈ Icc 0 (log n)) (upper : Bool) :
    (phasepivot18Support upper n α h : Set ℕ) = Orbit11Supports upper n α h := by
  rw [← pivotrows18_eq ha hh upper]
  simp only [phasepivot18Support,pivotrows18Support,pivotrows18Keys,phasepivot18_count ha]

end Selection
