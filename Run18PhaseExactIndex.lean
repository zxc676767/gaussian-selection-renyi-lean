import Run18PhaseExactAngles

/-! The candidate index set agrees with the full stationary table in both directions. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

variable {upper : Bool}

open Classical in
def phaseexact18Row (upper : Bool) (n k l m : ℕ) (α h : ℝ) : Finset (Orbit11Index n) :=
  if hc : Orbit11Strip upper n k l m h then
    (phaseexact18Angles k l m α h).image (fun t => ⟨k,l,m,t,hc.1⟩)
  else ∅

open Classical in
def phaseexact18Index (upper : Bool) (n : ℕ) (α h : ℝ) : Finset (Orbit11Index n) :=
  (Finset.range (n+1)).biUnion fun k =>
    (Finset.range (n+1-k)).biUnion fun l =>
      (Finset.range (n+1-k-l)).biUnion fun m => phaseexact18Row upper n k l m α h

theorem phaseexact18_index (ha : 1 < α) :
    phaseexact18Index upper n α h = scaletable18Index upper n α h := by
  classical
  have he (k l m : ℕ) : phaseexact18Row upper n k l m α h = scaletable18Row upper n k l m α h := by
    by_cases hs : Orbit11Strip upper n k l m h
    · rw [phaseexact18Row,scaletable18Row,dif_pos hs,dif_pos hs,phaseexact18_angles ha hs]
    rw [phaseexact18Row,scaletable18Row,dif_neg hs,dif_neg hs]
  simp only [phaseexact18Index,scaletable18Index,he]

end Selection
