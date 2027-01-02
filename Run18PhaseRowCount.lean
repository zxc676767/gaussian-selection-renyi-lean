import Run18PhaseRowCore

/-! In the finite-scale range the full phase integral equals the Gaussian stationary count plus one. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

variable {upper : Bool}

open MeasureTheory

theorem phaserow18_count (ha : 1 < α) (hr : Orbit11Row upper k l m)
    (hk : 0 < k) (hl : 0 < l) (hm : 0 < m)
    (lo : log k < h) (hi : h < log ((k:ℝ)+l+m))
    (hh : log ↑(k+l : ℕ) < h) :
    rootmass18On (phasearc18R (phasechart18F k l m α h)) 0 1
      ((rootdirect18Count k l m α h : ℝ) + 1) := by
  obtain ⟨G,he,h₀,h₁,_,hf,_,hs,hn⟩ := phaserow18_core ha hr hk hl hm lo hi
  apply rootmass18_congr zero_le_one (phaserow18_kernel he)
  have hw := phasesum18_count zero_lt_one (hf hh) hs
  rw [phasearc18Start,phasearc18End,if_pos h₀,if_pos h₁,hn] at hw
  convert hw using 1
  ring

theorem phaserow18_number (ha : 1 < α) (hr : Orbit11Row upper k l m)
    (hk : 0 < k) (hl : 0 < l) (hm : 0 < m)
    (lo : log k < h) (hi : h < log ((k:ℝ)+l+m))
    (hh : log ↑(k+l : ℕ) < h) :
    phaserank18C (phasechart18F k l m α h) 0 - 1 =
      ({t : ℝ | Orbit11Root k l m α h t}.ncard : ℝ) := by
  rw [phaserank18C,(phaserow18_count ha hr hk hl hm lo hi hh).2,add_sub_cancel_right,
    rootdirect18_count ha hr hk hl hm lo hi]

end Selection
