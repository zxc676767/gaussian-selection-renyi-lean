import Run18PhaseRowCount
import Run18ScaleTablePhase

/-! For a regular left endpoint the same improper limit is a consequence of absolute integrability and the exact count. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

variable {x y a b c v e K L M β H : ℝ}
variable {F G : ℝ → ℝ} {w : ℝ}
variable {upper : Bool}
open MeasureTheory

theorem phaselimit18_primitive (hf : IntervalIntegrable F volume 0 1) :
    Tendsto (fun x => ∫ t in x..1, F t) (𝓝[>] 0) (𝓝 (∫ t in (0:ℝ)..1, F t)) := by
  have hc := intervalIntegral.continuousOn_primitive_interval' hf right_mem_uIcc
  have ht : Tendsto (fun x => ∫ t in (1:ℝ)..x, F t) (𝓝[>] 0) (𝓝 (∫ t in (1:ℝ)..0, F t)) := by
    apply (hc 0 left_mem_uIcc).tendsto.mono_left
    rw [uIcc_of_le zero_le_one]
    exact nhdsWithin_le_of_mem (Icc_mem_nhdsGT zero_lt_one)
  rw [intervalIntegral.integral_symm 1 0]
  apply ht.neg.congr'
  filter_upwards with x
  exact (intervalIntegral.integral_symm 1 x).symm

theorem phaselimit18_high (ha : 1 < α) (hr : Orbit11Row upper k l m)
    (hk : 0 < k) (hl : 0 < l) (hm : 0 < m)
    (lo : log k < h) (hi : h < log ((k:ℝ)+l+m)) (hh : log ↑(k+l : ℕ) < h) :
    Tendsto (phaserank18C (scaletable18F k l m α h)) (𝓝[>] 0)
      (𝓝 ((rootdirect18Count k l m α h:ℝ) + 1)) := by
  obtain ⟨hI,he⟩ := phaserow18_count ha hr hk hl hm lo hi hh
  rw [← he]
  apply (phaselimit18_primitive hI).congr'
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with x hx
  exact phaserow18_tail (scaletable18_f ha hk hm lo hi).symm ⟨hx.1.le,hx.2⟩

end Selection
