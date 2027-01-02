import Run18PhaseLimitLow
import Run18PhaseLimitHigh

/-! Every admissible row has the unrounded phase count as an improper integral, including low entropy and the entropy anchor. Absolute integrability at a singular endpoint is a separate issue. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

variable {x y a b c v e K L M β H : ℝ}
variable {F G : ℝ → ℝ} {w : ℝ}
variable {upper : Bool}
open MeasureTheory

theorem phaselimit18_tail (ha : 1 < α) (hr : Orbit11Row upper k l m)
    (hk : 0 < k) (hl : 0 < l) (hm : 0 < m)
    (lo : log k < h) (hi : h < log ((k:ℝ)+l+m)) (hx : x ∈ Ioo (0:ℝ) 1) :
    IntervalIntegrable (phasearc18R (scaletable18F k l m α h)) volume x 1 := by
  obtain ⟨G,he,_,_,hf,_,_,hs,_⟩ := phaserow18_core ha hr hk hl hm lo hi
  have ht : AnalyticOnNhd ℝ G (Icc x 1) := fun t h => hf t ⟨hx.1.trans_le h.1,h.2⟩
  have hi' := phasesum18_count hx.2 ht (hs.subset (phaserank18_mono G hx.1.le))
  have he' := phaserow18_kernel (he.trans (scaletable18_f ha hk hm lo hi).symm)
  exact (rootmass18_congr hx.2.le (he'.mono (Ioo_subset_Ioo hx.1.le le_rfl)) hi').1

theorem phaselimit18_result (ha : 1 < α) (hr : Orbit11Row upper k l m)
    (hk : 0 < k) (hl : 0 < l) (hm : 0 < m)
    (lo : log k < h) (hi : h < log ((k:ℝ)+l+m)) :
    (∀ x ∈ Ioo (0:ℝ) 1, IntervalIntegrable (phasearc18R (scaletable18F k l m α h))
      volume x 1) ∧
    Tendsto (fun x => (∫ t in x..1, phasearc18R (scaletable18F k l m α h) t) - 1)
      (𝓝[>] 0) (𝓝 ({u : ℝ | Orbit11Root k l m α h u}.ncard : ℝ)) := by
  refine ⟨fun _ hx => phaselimit18_tail ha hr hk hl hm lo hi hx,?_⟩
  have ht : Tendsto (phaserank18C (scaletable18F k l m α h)) (𝓝[>] 0)
      (𝓝 ((rootdirect18Count k l m α h:ℝ) + 1)) := by
    rcases lt_or_ge (log ↑(k+l : ℕ)) h with hh|hh
    · exact phaselimit18_high ha hr hk hl hm lo hi hh
    exact phaselimit18_low ha hr hk hl hm lo hi hh
  rw [rootdirect18_count ha hr hk hl hm lo hi] at ht
  simpa only [phaserank18C,add_sub_cancel_right] using ht.sub_const 1

end Selection
