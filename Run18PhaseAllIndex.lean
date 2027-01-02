import Run18PhaseAllCount
import Run18PhaseRowResult
import Run18RootFullIndex

/-! A finite table using only phase integrals for the triple counts and ordered angular entries. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

variable {upper : Bool}

def phaseall18Angles (k l m : ℕ) (α h : ℝ) : Finset ℝ :=
  if l = 0 then {1/2}
  else (Finset.range (phaseall18N k l m α h)).image
    (fun j => phaserow18U k l m α h (j+1))

theorem phaseall18_angles (ha : 1 < α) (hs : Orbit11Strip upper n k l m h) :
    phaseall18Angles k l m α h = rootdirect18Row k l m α h := by
  rcases Nat.eq_zero_or_pos l with rfl|hl
  · simp [phaseall18Angles,rootdirect18Row]
  rcases hs.2.2 with h₀|⟨hm,lo,hi,hr⟩
  · exact (hl.ne' h₀.2.1).elim
  rw [phaseall18Angles,if_neg hl.ne',phaseall18_n ha hr hs.2.1 hl hm lo hi]
  exact phaserow18_result ha hr hs.2.1 hl hm lo hi

open Classical in
def phaseall18Row (upper : Bool) (n k l m : ℕ) (α h : ℝ) : Finset (Orbit11Index n) :=
  if hc : Orbit11Strip upper n k l m h then
    (phaseall18Angles k l m α h).image (fun t => ⟨k,l,m,t,hc.1⟩)
  else ∅

open Classical in
def phaseall18Index (upper : Bool) (n : ℕ) (α h : ℝ) : Finset (Orbit11Index n) :=
  (Finset.range (n+1)).biUnion fun k =>
    (Finset.range (n+1-k)).biUnion fun l =>
      (Finset.range (n+1-k-l)).biUnion fun m => phaseall18Row upper n k l m α h

theorem phaseall18_index (ha : 1 < α) :
    phaseall18Index upper n α h = rootfull18Index upper n α h := by
  classical
  have he (k l m : ℕ) : phaseall18Row upper n k l m α h = rootfull18Row upper n k l m α h := by
    by_cases hs : Orbit11Strip upper n k l m h
    · rw [phaseall18Row,rootfull18Row,dif_pos hs,dif_pos hs,phaseall18_angles ha hs]
    rw [phaseall18Row,rootfull18Row,dif_neg hs,dif_neg hs]
  simp only [phaseall18Index,rootfull18Index,he]

end Selection
