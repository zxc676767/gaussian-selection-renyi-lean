import Run18RootTableRow

/-! The finite multiplicity loops and the complete list in each row generate precisely all admissible indices. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

variable {upper : Bool}

open Classical in
def roottable18Index (upper : Bool) (n : ℕ) (α h : ℝ) : Finset (Orbit11Index n) :=
  (Finset.range (n+1)).biUnion fun k =>
    (Finset.range (n+1-k)).biUnion fun l =>
      (Finset.range (n+1-k-l)).biUnion fun m => roottable18Row upper n k l m α h

theorem roottable18_index (ha : 1 < α) (I : Orbit11Index n) :
    I ∈ roottable18Index upper n α h ↔ I.allowed upper α h := by
  classical
  simp only [roottable18Index,Finset.mem_biUnion,Finset.mem_range,roottable18_row ha]
  constructor
  · rintro ⟨_,_,_,_,_,_,_,_,_,hI⟩
    exact hI
  intro hI
  have hn := I.bound
  exact ⟨I.k,by omega,I.l,by omega,I.m,by omega,rfl,rfl,rfl,hI⟩

theorem roottable18_finite (ha : 1 < α) (upper : Bool) (n : ℕ) (h : ℝ) :
    {I : Orbit11Index n | I.allowed upper α h}.Finite :=
  (roottable18Index upper n α h).finite_toSet.subset
    fun I hI => (roottable18_index ha I).mpr hI

end Selection
