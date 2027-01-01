import Run18ValueRatio
import Run18ValueStep
import Run18BarrierLimit

noncomputable section
open Real Filter
open scoped Topology
namespace Selection

theorem value18_gap :
    Tendsto (fun k : ℝ => k-value18L k) atTop (𝓝 0) := by
  have hs : Tendsto (fun k : ℝ => 2*log k/k) atTop (𝓝 0) := by
    simpa only [pow_one,one_mul,add_zero,mul_zero,mul_div_assoc] using
      (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).const_mul 2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hs ?_ ?_
  · filter_upwards [eventually_ge_atTop (1:ℝ)] with k hk using (value18_diff hk).1
  filter_upwards [eventually_ge_atTop (1:ℝ)] with k hk using (value18_diff hk).2

theorem value18_speed {a h : ℝ} (ha : 1 < a) :
    Tendsto (fun m => (barrier18K m)^2 * value18D a h m) atTop (𝓝 0) := by
  have hx : Tendsto (fun m : ℕ => log (m:ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have ht := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 (a-1)
    (sub_pos.mpr ha)).comp hx
  have hg : Tendsto (fun m : ℕ =>
      2 * (log (m:ℝ)*exp (-((a-1)*log m))) / (value18R a h)^(a-1)) atTop (𝓝 0) := by
    simpa only [Function.comp_def,Real.rpow_one,neg_mul,mul_zero,zero_div] using
      (ht.const_mul 2).div_const ((value18R a h)^(a-1))
  apply hg.congr'
  filter_upwards [eventually_gt_atTop 0] with m hm
  dsimp only [value18D]
  rw [barrier18_K_sq hm]
  ring

theorem value18_rapid {a h : ℝ} (ha : 1 < a) (c : ℝ) :
    Tendsto (fun m => barrier18K m * (value18D a h m*(barrier18K m+c))) atTop (𝓝 0) := by
  have hi := barrier18_K_limit.inv_tendsto_atTop
  have hh := (value18_speed (h := h) ha).mul
    ((tendsto_const_nhds (x := (1:ℝ))).add (hi.const_mul c))
  rw [zero_mul] at hh
  apply hh.congr'
  filter_upwards [eventually_gt_atTop 1] with m hm
  have hk := (barrier18_K_pos hm).ne'
  field_simp
  ring

end Selection
