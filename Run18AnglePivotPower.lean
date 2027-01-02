import Run18AngleTraceResult
import Run18NewtonRowsGlobal

/-! Fixed-endpoint weighted phase integrals recover every signed moment for elimination. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

variable {upper : Bool}

open Classical in
def anglepivot18Power (upper : Bool) (n k l m : ℕ) (α h : ℝ) (j : ℕ) :=
  if Orbit11Strip upper n k l m h then
    angletrace18Moment k l m α h fun w => (orbit11Signed upper w)^j
  else 0

def anglepivot18Global (upper : Bool) (n : ℕ) (α h : ℝ) (j : ℕ) :=
  ∑ b ∈ newtonrows18Keys n, anglepivot18Power upper n b.1 b.2.1 b.2.2 α h j

theorem anglepivot18_power (ha : 1 < α) (upper : Bool) (n k l m : ℕ) (h : ℝ) :
    anglepivot18Power upper n k l m α h = newtonrows18Power upper n k l m α h := by
  classical
  funext j
  by_cases hs : Orbit11Strip upper n k l m h
  · rw [anglepivot18Power,newtonrows18Power,if_pos hs,if_pos hs,angletrace18_result ha hs,
      rootmoment18_power ha hs]
  simp [anglepivot18Power,newtonrows18Power,hs]

theorem anglepivot18_global (ha : 1 < α) (upper : Bool) (n : ℕ) (h : ℝ) :
    anglepivot18Global upper n α h = newtonrows18Global upper n α h := by
  funext j
  simp only [anglepivot18Global,newtonrows18Global,anglepivot18_power ha]

end Selection
