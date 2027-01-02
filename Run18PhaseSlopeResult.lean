import Run18PhaseSlopeMinor
import Run18PhaseSlopePath
import Run18PhaseChartResult

/-! A quantitative logarithmic derivative bound at the singular left endpoint. The estimate holds unchanged for any extension agreeing on the open arc. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

variable {x y a b c v e K L M β H : ℝ}
variable {F G : ℝ → ℝ} {w : ℝ}

theorem phaseslope18_result (ha : 1 < α) (hk : 0 < k) (hl : 0 < l) (hm : 0 < m)
    (lo : log k < h) (hi : h < log ((k:ℝ)+l+m)) (hh : h ≤ log ↑(k+l : ℕ))
    (he : EqOn G (phasechart18F k l m α h) (Ioo 0 1))
    (hu : u ∈ Ioo 0 (phaselow18Cut α (k+l+m))) :
    0 < G u ∧ 1/(3*u) ≤ deriv G u / G u := by
  have hs : u < 1/8 := (lt_min_iff.mp hu.2).1
  have ht : u ∈ Ioo (0:ℝ) 1 := ⟨hu.1,by linarith only [hs]⟩
  have hf : AnalyticAt ℝ G u := (phasechart18_interior ha hk hl hm lo hi u ht).congr
    (by
      filter_upwards [isOpen_Ioo.mem_nhds ht] with v hv
      exact (he hv).symm)
  obtain ⟨hp,hw⟩ := phaselow18_result ha hk hl hm lo hi hh hu
  have hg : G u = u*(1-u)*rootdirect18F k l m α h u := he ht
  refine phaseslope18_minor hf.differentiableAt hu.1 hs hg hp hw ?_
  intro v hv
  rw [he (show v ∈ Ioo (0:ℝ) 1 from ⟨hu.1.trans hv.1,hv.2⟩),phasechart18F]
  exact mul_le_mul_of_nonneg_left (phaseslope18_path ha hk hl hm lo hi ht hv)
    (mul_nonneg (hu.1.trans hv.1).le (sub_nonneg.mpr hv.2.le))

end Selection
