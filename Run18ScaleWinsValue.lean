import Run18ScaleTableResult
import Run18PhaseAllResult

/-! Evaluate every nonuniform label at the recovered radius. Uniform labels bypass the integral. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

variable {upper : Bool}

def scalewins18Point (α h : ℝ) (I : Orbit11Index n) :=
  if I.m = 0 then orbit11Uniform n I.k
  else (Orbit11Block.canon I.bound).ray I.u (scaletable18D I.k I.l I.m α h I.u)

def scalewins18Value (α h : ℝ) (I : Orbit11Index n) :=
  if I.m = 0 then orbit11UniformWidth I.k
  else orbit11Value I.k I.l I.m I.u (scaletable18D I.k I.l I.m α h I.u)

theorem scalewins18_value (ha : 1 < α) (I : Orbit11Index n)
    (hI : I ∈ scaletable18Index upper n α h) :
    scalewins18Point α h I = orbit11Point α h I.u I.bound ∧
    scalewins18Value α h I = rootfull18Value α h I := by
  obtain ⟨hs,hu⟩ := I.strip ((scaletable18_result ha I).mp hI)
  unfold scalewins18Point scalewins18Value rootfull18Value orbit11Point orbit11Track
  rcases hs.2.2 with he|⟨hm,lo,hi,_⟩
  · simp only [if_pos he.1,and_self]
  rw [scaletable18_d ha hs.2.1 hm lo hi hu]
  exact ⟨rfl,rfl⟩

end Selection
