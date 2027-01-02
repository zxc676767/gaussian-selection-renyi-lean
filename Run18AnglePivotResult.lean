import Run18AnglePivotCount
import Run18PivotRowsSupport

/-! All optimal support sizes from fixed-endpoint weighted phase integrals, including every tie. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

variable {upper : Bool}

def anglepivot18Support (upper : Bool) (n : ℕ) (α h : ℝ) :=
  ((newtonrows18Keys n).filter fun b =>
    0 < anglepivot18Count upper n b.1 b.2.1 b.2.2 α h).image fun b => b.1+b.2.1+b.2.2

theorem anglepivot18_result [NeZero n] (ha : 1 < α) (hh : h ∈ Icc 0 (log n)) (upper : Bool) :
    (anglepivot18Support upper n α h : Set ℕ) = Orbit11Supports upper n α h := by
  rw [← pivotrows18_eq ha hh upper]
  simp only [anglepivot18Support,pivotrows18Support,pivotrows18Keys,anglepivot18_count ha]

end Selection
