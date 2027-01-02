import Run18RootListResult

/-! Each integer triple is filtered before evaluating the angular list. Retain the exact proof of its dimension bound in the index. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

variable {upper : Bool}

open Classical in
def roottable18Row (upper : Bool) (n k l m : ℕ) (α h : ℝ) : Finset (Orbit11Index n) :=
  if hc : Orbit11Strip upper n k l m h then
    (rootlist18Row k l m α h).image (fun t => ⟨k,l,m,t,hc.1⟩)
  else ∅

theorem roottable18_row (ha : 1 < α) (I : Orbit11Index n) :
    I ∈ roottable18Row upper n k l m α h ↔
    I.k = k ∧ I.l = l ∧ I.m = m ∧ I.allowed upper α h := by
  classical
  constructor
  · intro hI
    unfold roottable18Row at hI
    split at hI
    next hc =>
      obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hI
      exact ⟨rfl,rfl,rfl,(rootlist18_result ha _).mpr ⟨hc,hu⟩⟩
    simp at hI
  rintro ⟨rfl,rfl,rfl,hI⟩
  obtain ⟨hc,hu⟩ := (rootlist18_result ha I).mp hI
  rw [roottable18Row,dif_pos hc]
  exact Finset.mem_image.mpr ⟨I.u,hu,rfl⟩

end Selection
