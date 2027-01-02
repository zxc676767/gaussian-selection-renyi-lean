import Run18ShiftPairBase

/-! Continuity at the origin is needed to vary the support. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection


variable {x y s t u a b m : ℝ}

theorem shiftpair18_continuous : Continuous shiftpair18F := by
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hx : x = 0
  · subst x
    rw [continuousAt_iff_continuous_left'_right']
    simp only [ContinuousWithinAt,shiftpair18_zero]
    refine ⟨?_,shiftpair18_right⟩
    have hl : Tendsto (fun x : ℝ => -x) (𝓝[<] 0) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
      · simpa only [neg_zero] using
          ((continuous_neg.tendsto (0:ℝ)).mono_left (nhdsWithin_le_nhds (s := Iio 0)))
      filter_upwards [self_mem_nhdsWithin] with y hy using neg_pos.mpr (show y < (0:ℝ) from hy)
    have ht := (shiftpair18_right.comp hl).neg
    rw [neg_zero] at ht
    apply ht.congr'
    filter_upwards with y
    change -shiftpair18F (-y) = shiftpair18F y
    rw [shiftpair18F,shiftpair18F,log_neg_eq_log]
    ring
  unfold shiftpair18F
  exact continuousAt_id.mul ((((Real.continuousAt_log hx).sub continuousAt_const).pow 2).add
    continuousAt_const)

end Selection
