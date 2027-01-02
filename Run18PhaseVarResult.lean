import Run18PhaseVarWidth
import Run18PhaseVarTail

/-! Absolute integrability of the width derivative on the full arc and the exact increment between the true vertices, including the entropy anchor. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

variable {F G W g : ℝ → ℝ} {a b x z : ℝ} {upper : Bool}
open MeasureTheory

theorem phasevar18_integrable (ha : 1 < α) (hk : 0 < k) (hl : 0 < l) (hm : 0 < m)
    (lo : log k < h) (hi : h < log ((k:ℝ)+l+m)) :
    IntervalIntegrable (deriv (orbit11Track k l m α h)) volume 0 1 := by
  obtain ⟨W,he,_,hc,hh⟩ := phasewidth18_result ha hk hl hm lo hi
  rcases lt_or_ge (log ↑(k+l : ℕ)) h with h'|h'
  · exact phasevar18_tail he le_rfl zero_le_one (hh h').2
  have hp := phaselow18_pos ha (k+l+m)
  have hb : phaselow18Cut α (k+l+m) ≤ 1/8 := min_le_left _ _
  have hx := (phasevar18_width ha hk hl hm lo hi h' (right_mem_Ioc.mpr hp)).1
  exact hx.trans (phasevar18_tail he hp.le (by linarith only [hb])
    (fun t ht => hc t ⟨hp.trans_le ht.1,ht.2⟩))

theorem phasevar18_result (ha : 1 < α) (hk : 0 < k) (hl : 0 < l) (hm : 0 < m)
    (lo : log k < h) (hi : h < log ((k:ℝ)+l+m)) :
    rootmass18On (deriv (orbit11Track k l m α h)) 0 1
      (orbit11Track k 0 (l+m) α h (1/2) - phasetrace18Left k l m α h) := by
  have hint := phasevar18_integrable ha hk hl hm lo hi
  obtain ⟨W,he,h₀,h₁,hc⟩ := phasevar18_extend ha hk hl hm lo hi
  have hd (t : ℝ) (ht : t ∈ Ioo (0:ℝ) 1) :
      HasDerivAt W (deriv (orbit11Track k l m α h) t) t := by
    apply (phasewidth18_interior ha hk hl hm lo hi t ht).differentiableAt.hasDerivAt.congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with y hy
    exact he hy
  exact ⟨hint,by rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hc hd hint,
    h₁,h₀]⟩

end Selection
