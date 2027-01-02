import Run18LabelOrbitRow
import Run18LabelBlockImage

/-! In a fixed row the orbits of the winning angles form a disjoint union, including all coordinate permutations. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

variable {upper : Bool} {p : Fin n → ℝ} [NeZero n]

open Classical in
theorem labelorbit18_union (ha : 1 < α) (hh : h ∈ Icc 0 (log n))
    (hs : Orbit11Strip upper n k l m h) :
    labelorbit18Row upper n k l m α h =
      (rootmoment18Angles α hs).biUnion (fun u =>
        labelblock18Orbit (orbit11Point α h u hs.1)) := by
  classical
  ext p
  rw [labelorbit18_mem ha hh,Finset.mem_biUnion]
  constructor
  · intro ho
    obtain ⟨u,⟨hu,σ,he⟩,_⟩ := (rootclass18_result ha hh hs).mp ho
    exact ⟨u,hu,Finset.mem_image.mpr ⟨σ,Finset.mem_univ _,he.symm⟩⟩
  rintro ⟨u,hu,hp⟩
  obtain ⟨σ,_,he⟩ := Finset.mem_image.mp hp
  exact rootclass18_back ha hs hu σ he.symm

theorem labelorbit18_separate (ha : 1 < α) (hs : Orbit11Strip upper n k l m h)
    {v : ℝ} (hu : u ∈ rootmoment18Angles α hs) (hv : v ∈ rootmoment18Angles α hs)
    (hne : u ≠ v) :
    Disjoint (labelblock18Orbit (orbit11Point α h u hs.1))
      (labelblock18Orbit (orbit11Point α h v hs.1)) := by
  classical
  refine Finset.disjoint_left.mpr fun p hp hq => ?_
  obtain ⟨σ,_,he⟩ := Finset.mem_image.mp hp
  obtain ⟨τ,_,hf⟩ := Finset.mem_image.mp hq
  exact hne (rootclass18_unique ha hs (Finset.mem_filter.mp hu).1
    (Finset.mem_filter.mp hv).1 σ τ he.symm hf.symm)

end Selection
