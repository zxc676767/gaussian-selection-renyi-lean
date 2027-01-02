import Run18ScaleTablePhase

/-! Counts and ranked angles use the signed radial reconstruction at every evaluation point. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

variable {upper : Bool}

def scaletable18N (k l m : ℕ) (α h : ℝ) : ℕ :=
  let F := scaletable18F k l m α h
  ⌊if log ↑(k+l : ℕ) < h then phaserank18C F 0 - 1 else phasecap18Count F⌋₊

def scaletable18Angles (k l m : ℕ) (α h : ℝ) : Finset ℝ :=
  if l = 0 then {1/2}
  else (Finset.range (scaletable18N k l m α h)).image
    (fun j => phaserank18At (scaletable18F k l m α h) (j+1))

theorem scaletable18_n (ha : 1 < α) (hk : 0 < k) (hm : 0 < m)
    (lo : log k < h) (hi : h < log ((k:ℝ)+l+m)) :
    scaletable18N k l m α h = phaseall18N k l m α h := by
  unfold scaletable18N phaseall18N
  dsimp only
  rw [scaletable18_layer ha hk hm lo hi,phaserow18_tail (scaletable18_f ha hk hm lo hi)
    (left_mem_Ico.mpr zero_lt_one)]

theorem scaletable18_angles (ha : 1 < α) (hs : Orbit11Strip upper n k l m h) :
    scaletable18Angles k l m α h = phaseall18Angles k l m α h := by
  by_cases hl : l = 0
  · simp [scaletable18Angles,phaseall18Angles,hl]
  obtain ⟨_,hk,he⟩ := hs
  rcases he with h₀|⟨hm,lo,hi,_⟩
  · exact (hl h₀.2.1).elim
  simp only [scaletable18Angles,phaseall18Angles,phaserow18U,scaletable18_n ha hk hm lo hi,
    phaserow18_at (scaletable18_f ha hk hm lo hi)]

end Selection
