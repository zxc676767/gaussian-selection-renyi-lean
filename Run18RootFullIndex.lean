import Run18RootDirectResult
import Run18RootTableIndex

/-! Bounded integer loops and a direct integral for each ranked angle give exactly the stationary table. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

variable {upper : Bool}

open Classical in
def rootfull18Row (upper : Bool) (n k l m : ℕ) (α h : ℝ) : Finset (Orbit11Index n) :=
  if hc : Orbit11Strip upper n k l m h then
    (rootdirect18Row k l m α h).image (fun t => ⟨k,l,m,t,hc.1⟩)
  else ∅

open Classical in
def rootfull18Index (upper : Bool) (n : ℕ) (α h : ℝ) : Finset (Orbit11Index n) :=
  (Finset.range (n+1)).biUnion fun k =>
    (Finset.range (n+1-k)).biUnion fun l =>
      (Finset.range (n+1-k-l)).biUnion fun m => rootfull18Row upper n k l m α h

theorem rootfull18_index (ha : 1 < α) :
    rootfull18Index upper n α h = roottable18Index upper n α h := by
  classical
  have he : ∀ k l m, rootfull18Row upper n k l m α h = roottable18Row upper n k l m α h := by
    intro k l m
    by_cases hs : Orbit11Strip upper n k l m h
    · rw [rootfull18Row,roottable18Row,dif_pos hs,dif_pos hs,rootdirect18_result ha hs]
    rw [rootfull18Row,roottable18Row,dif_neg hs,dif_neg hs]
  simp only [rootfull18Index,roottable18Index,he]

end Selection
