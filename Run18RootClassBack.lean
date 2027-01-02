import Run18RootClassUnique
import Orbit11Pattern

/-! Permuting a winning angle yields an optimum in the indicated multiplicity class. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

variable {upper : Bool} {p : Fin n → ℝ} [NeZero n]

theorem rootclass18_back (ha : 1 < α) (hs : Orbit11Strip upper n k l m h)
    (hu : u ∈ rootmoment18Angles α hs) (σ : Equiv.Perm (Fin n))
    (he : p = orbit11Point α h u hs.1 ∘ σ) :
    Orbit11Opt upper α h p ∧ Orbit11Pattern p k l m := by
  classical
  rw [rootmoment18Angles,Finset.mem_filter] at hu
  have hI := rootclass18_index ha hs hu.1
  have hm := (rootmoment18_opt ha hs hu.1).mpr hu.2
  have ht : u ∈ Ioo (0:ℝ) 1 := (Orbit11Index.strip _ hI).2
  refine ⟨(orbit11_opt_iff ha).mpr ⟨k,l,m,hs,u,ht,hm,σ,he⟩,?_⟩
  rw [he]
  exact (hs.pattern ha ht).perm σ

end Selection
