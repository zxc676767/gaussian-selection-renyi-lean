import Run18RootFullWin
import Orbit11Threshold

/-! Signing the objective selects maxima and minima by the same weak comparison. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

variable {upper : Bool}

def signrows18Score (upper : Bool) (α h : ℝ) (I : Orbit11Index n) :=
  orbit11Signed upper (rootfull18Value α h I)

theorem signrows18_signed (I : Orbit11Index n)
    (hi : I ∈ rootfull18Index upper n α h) :
    (∀ J ∈ rootfull18Index upper n α h, signrows18Score upper α h J ≤
      signrows18Score upper α h I) ↔ I ∈ rootfull18Win upper n α h := by
  classical
  simp only [rootfull18Win,Finset.mem_filter,hi,true_and]
  cases upper <;> simp [signrows18Score,orbit11Signed]

theorem signrows18_sub (upper : Bool) (n k l m : ℕ) (α h : ℝ) :
    rootfull18Row upper n k l m α h ⊆ rootfull18Index upper n α h := by
  classical
  intro I hi
  have hb : k+l+m ≤ n := by
    unfold rootfull18Row at hi
    split at hi
    next hs => exact hs.1
    simp at hi
  simp only [rootfull18Index,Finset.mem_biUnion,Finset.mem_range]
  exact ⟨k,by omega,l,by omega,m,by omega,hi⟩

end Selection
