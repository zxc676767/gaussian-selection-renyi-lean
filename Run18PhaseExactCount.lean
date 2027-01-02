import Run18PhaseExactPower
import Run18PivotRowsResult

/-! Winning counts and multiplicities from the moments at the uncut limit. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

variable {upper : Bool}

def phaseexact18Count (upper : Bool) (n k l m : ℕ) (α h : ℝ) :=
  let μ := phaseexact18Global upper n α h
  let ν := phaseexact18Power upper n k l m α h
  pivotrows18Read ⌊μ 0⌋₊ ⌊ν 0⌋₊ μ ν

theorem phaseexact18_count (ha : 1 < α) (upper : Bool) (n k l m : ℕ) (h : ℝ) :
    phaseexact18Count upper n k l m α h = pivotrows18Count upper n k l m α h := by
  simp only [phaseexact18Count,pivotrows18Count,phaseexact18_global ha,phaseexact18_power ha]

variable [NeZero n]

theorem phaseexact18_opt_angles (ha : 1 < α) (hh : h ∈ Icc 0 (log n))
    (hs : Orbit11Strip upper n k l m h) :
    phaseexact18Count upper n k l m α h = ((rootmoment18Angles α hs).card : ℝ) := by
  rw [phaseexact18_count ha,pivotrows18_angles ha hh hs]

theorem phaseexact18_pattern (ha : 1 < α) (hh : h ∈ Icc 0 (log n))
    (upper : Bool) (k l m : ℕ) :
    0 < phaseexact18Count upper n k l m α h ↔
      ∃ p : Fin n → ℝ, Orbit11Opt upper α h p ∧ Orbit11Pattern p k l m := by
  rw [phaseexact18_count ha,pivotrows18_result ha hh]

end Selection
