import Run18PhaseVarInitial
import Run18PhaseOrderResult

/-! At low entropy the exact variation from the limiting vertex equals the width increment on the entire explicit initial segment. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

variable {F G W g : ℝ → ℝ} {a b x z : ℝ} {upper : Bool}
open MeasureTheory

theorem phasevar18_width (ha : 1 < α) (hk : 0 < k) (hl : 0 < l) (hm : 0 < m)
    (lo : log k < h) (hi : h < log ((k:ℝ)+l+m)) (hh : h ≤ log ↑(k+l : ℕ))
    (hx : x ∈ Ioc 0 (phaselow18Cut α (k+l+m))) :
    IntervalIntegrable (deriv (orbit11Track k l m α h)) volume 0 x ∧
    (∫ t in (0:ℝ)..x, |deriv (orbit11Track k l m α h) t|) =
      orbit11Track k l m α h x - phasevertex18W k l α h := by
  have hb : x ≤ 1/8 := hx.2.trans (min_le_left _ _)
  have ht : x < 1 := by linarith only [hb]
  apply phasevar18_initial hx.1 (phasevertex18_result ha hk hl hm lo hi hh)
  · exact fun t h' => (phasewidth18_interior ha hk hl hm lo hi t
      ⟨h'.1,h'.2.trans_lt ht⟩).differentiableAt
  exact ((phaseorder18_result ha hk hl hm lo hi).2 hh).mono (Ioo_subset_Ioo le_rfl hx.2)

theorem phasevar18_extend (ha : 1 < α) (hk : 0 < k) (hl : 0 < l) (hm : 0 < m)
    (lo : log k < h) (hi : h < log ((k:ℝ)+l+m)) :
    ∃ W : ℝ → ℝ, EqOn W (orbit11Track k l m α h) (Ioo 0 1) ∧
      W 0 = phasetrace18Left k l m α h ∧ W 1 = orbit11Track k 0 (l+m) α h (1/2) ∧
      ContinuousOn W (Icc 0 1) := by
  obtain ⟨W,he,hw,hc,hh⟩ := phasewidth18_result ha hk hl hm lo hi
  rcases lt_or_ge (log ↑(k+l : ℕ)) h with h'|h'
  · obtain ⟨h₀,hw'⟩ := hh h'
    exact ⟨W,he,by rw [phasetrace18Left,if_pos h',h₀],hw,
      fun t ht => (hw' t ht).continuousAt.continuousWithinAt⟩
  let z := phasevertex18W k l α h
  have ht : Tendsto W (𝓝[>] 0) (𝓝 z) := by
    apply (phasevertex18_result ha hk hl hm lo hi h').congr'
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with x hx
    exact (he hx).symm
  refine ⟨phasevar18Left W z,fun _ hp =>
    (phasevar18_germ W z hp.1).eq_of_nhds.trans (he hp),?_,?_,
    phasevar18_left ht (fun t hv => (hc t hv).continuousAt)⟩
  · rw [phasevar18Left,if_pos rfl,phasetrace18Left,if_neg (not_lt.mpr h')]
  rw [phasevar18Left,if_neg one_ne_zero,hw]

end Selection
