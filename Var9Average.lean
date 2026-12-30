import Var9Hinge
noncomputable section
open Real Set MeasureTheory Filter
open scoped Topology
namespace Selection

def var9Avg (x : ℝ) (ν : Measure ℝ) (t : ℝ) := ∫ u, var9H x u t ∂ν

theorem var9_bound (x u t : ℝ) : ‖var9H x u t‖ ≤ |osc9Z x t| := by
  have h : osc9Z x u ≤ 0 := Real.log_nonpos (gaussianPhi_pos _).le (gaussianPhi_le_one _)
  rw [Real.norm_eq_abs,var9H,abs_of_nonneg (le_max_right _ _)]
  exact max_le (by linarith only [h,neg_le_abs (osc9Z x t)]) (abs_nonneg _)

theorem var9_continuous (x t : ℝ) : Continuous (fun u => var9H x u t) :=
  ((pg9_Z x).1.sub continuous_const).max continuous_const

variable (x : ℝ) (ν : Measure ℝ) [IsProbabilityMeasure ν]

omit [IsProbabilityMeasure ν] in
theorem var9_avg_nonneg (t : ℝ) : 0 ≤ var9Avg x ν t :=
  integral_nonneg (fun _ => le_max_right _ _)

theorem var9_avg_pg : Pg9 (var9Avg x ν) := by
  have hi t : Integrable (fun u => var9H x u t) ν :=
    (integrable_const |osc9Z x t|).mono' (var9_continuous x t).aestronglyMeasurable
      (Eventually.of_forall fun u => var9_bound x u t)
  apply (pg9_Z x).abs.mono
  · apply continuous_iff_continuousAt.mpr
    intro t
    apply continuousAt_of_dominated (F := fun s u => var9H x u s)
      (bound := fun _ => |osc9Z x t|+1)
      (Eventually.of_forall fun s => (hi s).1) _ (integrable_const _)
      (Eventually.of_forall fun u => (var9_major x u).1.continuousAt)
    have ht := (pg9_Z x).1.abs.continuousAt (x := t)
    filter_upwards [ht.eventually (gt_mem_nhds (lt_add_one |osc9Z x t|))] with s hs
    exact Eventually.of_forall fun u => (var9_bound x u s).trans hs.le
  intro t
  rw [abs_of_nonneg (var9_avg_nonneg x ν t)]
  have h := integral_mono (hi t) (integrable_const |osc9Z x t|) (fun u =>
    (le_abs_self _).trans (by rw [← Real.norm_eq_abs];exact var9_bound x u t))
  simpa [var9Avg] using h

end Selection
