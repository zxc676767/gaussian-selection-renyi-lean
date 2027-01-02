import Run18PhaseTrimResult
import Run18NewtonRowsGlobal

/-! Phase moments feed the same finite power-sum vectors as the direct integral table. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

variable {upper : Bool}

open Classical in
def phasepivot18Power (upper : Bool) (n k l m : ℕ) (α h : ℝ) (j : ℕ) :=
  if Orbit11Strip upper n k l m h then
    phasetrim18Moment k l m α h fun w => (orbit11Signed upper w)^j
  else 0

def phasepivot18Global (upper : Bool) (n : ℕ) (α h : ℝ) (j : ℕ) :=
  ∑ b ∈ newtonrows18Keys n, phasepivot18Power upper n b.1 b.2.1 b.2.2 α h j

theorem phasepivot18_power (ha : 1 < α) (upper : Bool) (n k l m : ℕ) (h : ℝ) :
    phasepivot18Power upper n k l m α h = newtonrows18Power upper n k l m α h := by
  classical
  funext j
  by_cases hs : Orbit11Strip upper n k l m h
  · rw [phasepivot18Power,newtonrows18Power,if_pos hs,if_pos hs,phasetrim18_result ha hs,
      rootmoment18_power ha hs]
  simp [phasepivot18Power,newtonrows18Power,hs]

theorem phasepivot18_global (ha : 1 < α) (upper : Bool) (n : ℕ) (h : ℝ) :
    phasepivot18Global upper n α h = newtonrows18Global upper n α h := by
  funext j
  simp only [phasepivot18Global,newtonrows18Global,phasepivot18_power ha]

end Selection
