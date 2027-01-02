import Run18PhaseTrimCut
import Run18PhaseAllIndex

/-! The positive cut before the first stationary angle is itself given by the phase counts and thresholds. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

variable {upper : Bool}

def phasetrim18A (k l m : ℕ) (α h : ℝ) :=
  phasetrim18Cut (phasechart18F k l m α h) (phaseall18N k l m α h)

theorem phasetrim18_row (ha : 1 < α) (hr : Orbit11Row upper k l m)
    (hk : 0 < k) (hl : 0 < l) (hm : 0 < m)
    (lo : log k < h) (hi : h < log ((k:ℝ)+l+m)) :
    phasetrim18A k l m α h ∈ Ioo (0:ℝ) 1 ∧
    ∀ t, Orbit11Root k l m α h t → phasetrim18A k l m α h < t := by
  obtain ⟨G,he,_,h₁,hf,_,hz,hs,hn⟩ := phaserow18_core ha hr hk hl hm lo hi
  have ha' := phasetrim18_cut hf h₁ hs hn
  have he' : phasetrim18A k l m α h = phasetrim18Cut G (rootdirect18Count k l m α h) := by
    rw [phasetrim18A,phaseall18_n ha hr hk hl hm lo hi,phasetrim18Cut,phasetrim18Cut,
      phaserow18_at he]
  rw [he']
  rw [hz] at ha'
  exact ha'

end Selection
