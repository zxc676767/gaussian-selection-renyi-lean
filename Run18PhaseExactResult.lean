import Run18PhaseExactWinners
import Run18PhaseExactCount
import Run18PivotRowsSupport

/-! All optimal support sizes from improper weighted phase integrals, including every tie. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

variable {upper : Bool}

def phaseexact18Support (upper : Bool) (n : ℕ) (α h : ℝ) :=
  ((newtonrows18Keys n).filter fun b =>
    0 < phaseexact18Count upper n b.1 b.2.1 b.2.2 α h).image fun b => b.1+b.2.1+b.2.2

theorem phaseexact18_support [NeZero n] (ha : 1 < α) (hh : h ∈ Icc 0 (log n)) (upper : Bool) :
    (phaseexact18Support upper n α h : Set ℕ) = Orbit11Supports upper n α h := by
  rw [← pivotrows18_eq ha hh upper]
  simp only [phaseexact18Support,pivotrows18Support,pivotrows18Keys,phaseexact18_count ha]

theorem phaseexact18_result [NeZero n] (ha : 1 < α) (hh : h ∈ Icc 0 (log n)) (upper : Bool) :
    (∀ p, p ∈ phaseexact18Laws upper n α h ↔ Orbit11Opt upper α h p) ∧
    (∀ k l m, 0 < phaseexact18Count upper n k l m α h ↔
      ∃ p : Fin n → ℝ, Orbit11Opt upper α h p ∧ Orbit11Pattern p k l m) ∧
    (∀ k l m (hs : Orbit11Strip upper n k l m h),
      phaseexact18Count upper n k l m α h = ((rootmoment18Angles α hs).card : ℝ)) ∧
    (phaseexact18Support upper n α h : Set ℕ) = Orbit11Supports upper n α h :=
  ⟨fun _ => phaseexact18_winners ha hh,phaseexact18_pattern ha hh upper,
    fun _ _ _ hs => phaseexact18_opt_angles ha hh hs,phaseexact18_support ha hh upper⟩

end Selection
