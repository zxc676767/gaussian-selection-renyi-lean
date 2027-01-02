import Run18AngleRankResult
import Run18ScaleWinsResult

/-! The angle list uses the ceiling of one integral, with no evaluation below the explicit cutoff. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

variable {upper : Bool}

def angletable18Angles (k l m : ℕ) (α h : ℝ) : Finset ℝ :=
  if l = 0 then {1/2}
  else (Finset.range (anglecount18N k l m α h)).image
    (fun j => anglerank18U k l m α h (j+1))

theorem angletable18_number (ha : 1 < α) (hr : Orbit11Row upper k l m)
    (hk : 0 < k) (hl : 0 < l) (hm : 0 < m)
    (lo : log k < h) (hi : h < log ((k:ℝ)+l+m)) :
    anglecount18N k l m α h = scaletable18N k l m α h := by
  rw [(anglecount18_result ha hr hk hl hm lo hi).2,scaletable18_n ha hk hm lo hi,
    phaseall18_n ha hr hk hl hm lo hi,rootdirect18_count ha hr hk hl hm lo hi]

theorem angletable18_angles (ha : 1 < α) (hs : Orbit11Strip upper n k l m h) :
    angletable18Angles k l m α h = scaletable18Angles k l m α h := by
  rcases Nat.eq_zero_or_pos l with rfl|hl
  · simp [angletable18Angles,scaletable18Angles]
  rcases hs.2.2 with h₀|⟨hm,lo,hi,hr⟩
  · exact (hl.ne' h₀.2.1).elim
  simp only [angletable18Angles,scaletable18Angles,angletable18_number ha hr hs.2.1 hl hm lo hi,
    anglerank18_result ha hr hs.2.1 hl hm lo hi]

end Selection
