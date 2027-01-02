import Run18PhasePivotPower
import Run18PivotRowsResult

/-! The row count by phase power sums and bounded symmetric elimination agrees with the earlier integral rule. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

variable {upper : Bool}

def phasepivot18Count (upper : Bool) (n k l m : ℕ) (α h : ℝ) :=
  let μ := phasepivot18Global upper n α h
  let ν := phasepivot18Power upper n k l m α h
  pivotrows18Read ⌊μ 0⌋₊ ⌊ν 0⌋₊ μ ν

theorem phasepivot18_count (ha : 1 < α) (upper : Bool) (n k l m : ℕ) (h : ℝ) :
    phasepivot18Count upper n k l m α h = pivotrows18Count upper n k l m α h := by
  simp only [phasepivot18Count,pivotrows18Count,phasepivot18_global ha,phasepivot18_power ha]

variable [NeZero n]

theorem phasepivot18_angles (ha : 1 < α) (hh : h ∈ Icc 0 (log n))
    (hs : Orbit11Strip upper n k l m h) :
    phasepivot18Count upper n k l m α h = ((rootmoment18Angles α hs).card : ℝ) := by
  rw [phasepivot18_count ha,pivotrows18_angles ha hh hs]

theorem phasepivot18_pattern (ha : 1 < α) (hh : h ∈ Icc 0 (log n))
    (upper : Bool) (k l m : ℕ) :
    0 < phasepivot18Count upper n k l m α h ↔
      ∃ p : Fin n → ℝ, Orbit11Opt upper α h p ∧ Orbit11Pattern p k l m := by
  rw [phasepivot18_count ha,pivotrows18_result ha hh]

end Selection
