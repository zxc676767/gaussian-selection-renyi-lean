import Run18AnglePivotPower
import Run18PivotRowsResult

/-! Winning counts and multiplicities from the moments with explicit lower limits. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

variable {upper : Bool}

def anglepivot18Count (upper : Bool) (n k l m : ℕ) (α h : ℝ) :=
  let μ := anglepivot18Global upper n α h
  let ν := anglepivot18Power upper n k l m α h
  pivotrows18Read ⌊μ 0⌋₊ ⌊ν 0⌋₊ μ ν

theorem anglepivot18_count (ha : 1 < α) (upper : Bool) (n k l m : ℕ) (h : ℝ) :
    anglepivot18Count upper n k l m α h = pivotrows18Count upper n k l m α h := by
  simp only [anglepivot18Count,pivotrows18Count,anglepivot18_global ha,anglepivot18_power ha]

variable [NeZero n]

theorem anglepivot18_angles (ha : 1 < α) (hh : h ∈ Icc 0 (log n))
    (hs : Orbit11Strip upper n k l m h) :
    anglepivot18Count upper n k l m α h = ((rootmoment18Angles α hs).card : ℝ) := by
  rw [anglepivot18_count ha,pivotrows18_angles ha hh hs]

theorem anglepivot18_pattern (ha : 1 < α) (hh : h ∈ Icc 0 (log n))
    (upper : Bool) (k l m : ℕ) :
    0 < anglepivot18Count upper n k l m α h ↔
      ∃ p : Fin n → ℝ, Orbit11Opt upper α h p ∧ Orbit11Pattern p k l m := by
  rw [anglepivot18_count ha,pivotrows18_result ha hh]

end Selection
