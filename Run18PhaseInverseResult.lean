import Run18PhaseInverseBound
import Run18PhaseAbsResult

/-! On any admissible low-entropy row one can test the full family by absolute integrability of one ordinary derivative on an arbitrarily short explicit prefix. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

variable {F G W g : ℝ → ℝ} {a b x z : ℝ} {upper : Bool}
open MeasureTheory

theorem phaseinverse18_result (ha : 1 < α) (hr : Orbit11Row upper k l m)
    (hk : 0 < k) (hl : 0 < l) (hm : 0 < m)
    (lo : log k < h) (hi : h < log ((k:ℝ)+l+m)) (hh : h ≤ log ↑(k+l : ℕ))
    (hx : x ∈ Ioo 0 (phaselow18Cut α (k+l+m))) :
    PhaseAbs18Row k l m α h ↔
      IntervalIntegrable (deriv (phaseremove18Z (phasechart18F k l m α h))) volume 0 x := by
  have hb : x < 1/8 := (lt_min_iff.mp hx.2).1
  have ht : x < 1 := by linarith only [hb]
  rw [phaseabs18_result ha hr hk hl hm lo hi,← (phaseinverse18_bound ha hk hl hm lo hi hh hx).2.2]
  constructor
  · intro h0
    apply (h0 hh).mono_set
    rw [uIcc_of_le hx.1.le,uIcc_of_le zero_le_one]
    exact Icc_subset_Icc le_rfl ht.le
  intro h0 _
  apply h0.trans
  have h1 := phaselimit18_tail ha hr hk hl hm lo hi ⟨hx.1,ht⟩
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le ht.le] at h1 ⊢
  exact h1.congr_fun ((phaserow18_kernel (scaletable18_f ha hk hm lo hi)).mono
    (Ioo_subset_Ioo hx.1.le le_rfl)) measurableSet_Ioo

end Selection
