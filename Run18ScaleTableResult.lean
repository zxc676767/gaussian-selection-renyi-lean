import Run18ScaleTableAngles

/-! The signed radius and bounded phase integrals reproduce the stationary index table with no implicit scale choice. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

variable {upper : Bool}

open Classical in
def scaletable18Row (upper : Bool) (n k l m : ℕ) (α h : ℝ) : Finset (Orbit11Index n) :=
  if hc : Orbit11Strip upper n k l m h then
    (scaletable18Angles k l m α h).image (fun t => ⟨k,l,m,t,hc.1⟩)
  else ∅

open Classical in
def scaletable18Index (upper : Bool) (n : ℕ) (α h : ℝ) : Finset (Orbit11Index n) :=
  (Finset.range (n+1)).biUnion fun k =>
    (Finset.range (n+1-k)).biUnion fun l =>
      (Finset.range (n+1-k-l)).biUnion fun m => scaletable18Row upper n k l m α h

theorem scaletable18_index (ha : 1 < α) :
    scaletable18Index upper n α h = phaseall18Index upper n α h := by
  classical
  have he (k l m : ℕ) : scaletable18Row upper n k l m α h = phaseall18Row upper n k l m α h := by
    by_cases hs : Orbit11Strip upper n k l m h
    · rw [scaletable18Row,phaseall18Row,dif_pos hs,dif_pos hs,scaletable18_angles ha hs]
    rw [scaletable18Row,phaseall18Row,dif_neg hs,dif_neg hs]
  simp only [scaletable18Index,phaseall18Index,he]

theorem scaletable18_result (ha : 1 < α) (I : Orbit11Index n) :
    I ∈ scaletable18Index upper n α h ↔ I.allowed upper α h := by
  rw [scaletable18_index ha,phaseall18_index ha,rootfull18_index ha,roottable18_index ha]

end Selection
