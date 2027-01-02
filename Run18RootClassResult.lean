import Run18RootClassBack
import Run18RootClassCover

/-! Each globally optimal permutation class in a fixed admissible row has exactly one winning angle. Multiple labellings do not change the trace count. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

variable {upper : Bool} {p : Fin n → ℝ} [NeZero n]

theorem rootclass18_result (ha : 1 < α) (hh : h ∈ Icc 0 (log n))
    (hs : Orbit11Strip upper n k l m h) :
    Orbit11Opt upper α h p ∧ Orbit11Pattern p k l m ↔
      ∃! u : ℝ, u ∈ rootmoment18Angles α hs ∧
        ∃ σ : Equiv.Perm (Fin n), p = orbit11Point α h u hs.1 ∘ σ := by
  classical
  constructor
  · rintro ⟨ho,hp⟩
    obtain ⟨r,s,t,hr,u,hu,hp',σ,hσ⟩ := rootclass18_cover ha hh ho
    obtain ⟨rfl,rfl,rfl⟩ := hp.unique hp'
    refine ⟨u,⟨hu,σ,hσ⟩,?_⟩
    rintro v ⟨hv,τ,hτ⟩
    exact rootclass18_unique ha hs (Finset.mem_filter.mp hv).1
      (Finset.mem_filter.mp hu).1 τ σ hτ hσ
  rintro ⟨u,⟨hu,σ,he⟩,_⟩
  exact rootclass18_back ha hs hu σ he

end Selection
