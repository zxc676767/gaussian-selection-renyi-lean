import Run18PhaseAllCongr
import Run18PhaseCapResult
import Run18PhaseRowCount

/-! Exact phase counts on every admissible row, including the threshold entropy. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

variable {upper : Bool}

theorem phaseall18_count (ha : 1 < α) (hr : Orbit11Row upper k l m)
    (hk : 0 < k) (hl : 0 < l) (hm : 0 < m)
    (lo : log k < h) (hi : h < log ((k:ℝ)+l+m)) :
    phasecap18Count (phasechart18F k l m α h) = (rootdirect18Count k l m α h : ℝ) := by
  obtain ⟨G,he,_,h₁,hf,_,_,hs,hn⟩ := phaserow18_core ha hr hk hl hm lo hi
  rw [← hn,← phasecap18_result hf h₁ hs]
  unfold phasecap18Count
  apply congrArg orbit11Lift
  apply orbit11_length_congr
  intro t _
  rw [phaseall18_layer he]

def phaseall18N (k l m : ℕ) (α h : ℝ) : ℕ :=
  let F := phasechart18F k l m α h
  ⌊if log ↑(k+l : ℕ) < h then phaserank18C F 0 - 1 else phasecap18Count F⌋₊

theorem phaseall18_n (ha : 1 < α) (hr : Orbit11Row upper k l m)
    (hk : 0 < k) (hl : 0 < l) (hm : 0 < m)
    (lo : log k < h) (hi : h < log ((k:ℝ)+l+m)) :
    phaseall18N k l m α h = rootdirect18Count k l m α h := by
  unfold phaseall18N
  dsimp only
  split
  next hh =>
    rw [phaserow18_number ha hr hk hl hm lo hi hh,Nat.floor_natCast,
      rootdirect18_count ha hr hk hl hm lo hi]
  rw [phaseall18_count ha hr hk hl hm lo hi,Nat.floor_natCast]

end Selection
