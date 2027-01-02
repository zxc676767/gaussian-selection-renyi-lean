import Run18PhaseExactMoment
import Run18NewtonRowsGlobal

/-! Improper weighted phase integrals recover every signed moment for elimination. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

variable {upper : Bool}

open Classical in
def phaseexact18Power (upper : Bool) (n k l m : ℕ) (α h : ℝ) (j : ℕ) :=
  if Orbit11Strip upper n k l m h then
    phaseexact18Moment k l m α h fun w => (orbit11Signed upper w)^j
  else 0

def phaseexact18Global (upper : Bool) (n : ℕ) (α h : ℝ) (j : ℕ) :=
  ∑ b ∈ newtonrows18Keys n, phaseexact18Power upper n b.1 b.2.1 b.2.2 α h j

theorem phaseexact18_power (ha : 1 < α) (upper : Bool) (n k l m : ℕ) (h : ℝ) :
    phaseexact18Power upper n k l m α h = newtonrows18Power upper n k l m α h := by
  classical
  funext j
  by_cases hs : Orbit11Strip upper n k l m h
  · rw [phaseexact18Power,newtonrows18Power,if_pos hs,if_pos hs,phaseexact18_moment_power ha hs,
      rootmoment18_power ha hs]
  simp [phaseexact18Power,newtonrows18Power,hs]

theorem phaseexact18_global (ha : 1 < α) (upper : Bool) (n : ℕ) (h : ℝ) :
    phaseexact18Global upper n α h = newtonrows18Global upper n α h := by
  funext j
  simp only [phaseexact18Global,newtonrows18Global,phaseexact18_power ha]

end Selection
