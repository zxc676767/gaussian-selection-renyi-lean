import Run18ValueResidual
import Run18ValueSpeed

noncomputable section
open Real Filter
open scoped Topology
namespace Selection

theorem value18_shift_limit : Tendsto value18Shift atTop (𝓝 0) := by
  have h := value18_gap.comp barrier18_K_limit
  have hi : Tendsto (fun m : ℕ => 2/(m:ℝ)) atTop (𝓝 0) := by
    have hx : Tendsto (fun m : ℕ => (m:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
    simpa only [div_eq_mul_inv,mul_zero] using hx.inv_tendsto_atTop.const_mul 2
  simpa only [value18Shift,Function.comp_def,zero_pow (by decide : 2 ≠ 0),zero_div,add_zero]
    using ((h.pow 2).div_const 2).add hi

theorem value18_bound_limit {a h : ℝ} (ha : 1 < a) :
    Tendsto (value18Bound a h) atTop (𝓝 (√(2*π))) := by
  have hr := value18_rapid (h := h) ha (value18B (value18R a h))
  simpa only [value18Bound,add_zero] using
    ((tendsto_const_nhds (x := √(2*π))).add hr).add value18_shift_limit

theorem value18_eventual {a h : ℝ} (ha : 1 < a) (hh : 0 < h) :
    ∀ᶠ m in atTop, |barrier18K m * value18Delta a h m +
        (1-value18R a h)*log (barrier18K m)| ≤ value18Bound a h m := by
  have hl : Tendsto (fun m : ℕ => log (↑(m+1 : ℕ) : ℝ)) atTop atTop :=
    (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).comp (tendsto_add_atTop_nat 1)
  have hd := hl.const_mul_atTop (pow_pos (sub_pos.mpr ha) 2)
  filter_upwards [eventually_gt_atTop 1,hl.eventually (eventually_gt_atTop h),
    hd.eventually (eventually_ge_atTop 0.92),
    barrier18_K_limit.eventually (eventually_ge_atTop 1)] with m hm hu hw hk
  exact value18_residual hm ha ⟨hh,hu⟩ hw hk

end Selection
