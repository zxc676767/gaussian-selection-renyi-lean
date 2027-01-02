import Run18RootMomentResult
import Run18RootSelectOrbit
import Orbit11Pattern

/-! Every optimal law is represented at a winning angle of its own multiplicity row. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

variable {upper : Bool} {p : Fin n → ℝ} [NeZero n]

theorem rootclass18_cover (ha : 1 < α) (hh : h ∈ Icc 0 (log n))
    (ho : Orbit11Opt upper α h p) :
    ∃ k l m, ∃ hs : Orbit11Strip upper n k l m h, ∃ u ∈ rootmoment18Angles α hs,
      Orbit11Pattern p k l m ∧ ∃ σ : Equiv.Perm (Fin n), p = orbit11Point α h u hs.1 ∘ σ := by
  classical
  obtain ⟨I,hI,σ,he⟩ := (rootselect18_orbit ha hh).mp ho
  have hq : Orbit11Opt upper α h (I.law α h) :=
    (rootselect18_orbit ha hh).mpr ⟨I,hI,Equiv.refl _,rfl⟩
  simp only [rootselect18Index,Finset.mem_filter] at hI
  have hi := (roottable18_index ha I).mp hI.1
  obtain ⟨hs,hu⟩ := (rootlist18_result ha I).mp hi
  rw [← rootdirect18_result ha hs] at hu
  have hv := (I.track ha hi).1
  rw [← hv] at hq he
  refine ⟨I.k,I.l,I.m,hs,I.u,?_,?_,σ,he⟩
  · exact Finset.mem_filter.mpr ⟨hu,hq⟩
  rw [he]
  exact (hs.pattern ha (I.strip hi).2).perm σ

end Selection
