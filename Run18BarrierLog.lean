import Run18BarrierPinch
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Decay of the error in the linear coefficient on multiplying by
the extreme-value scale. -/
noncomputable section
open Real Filter
open scoped Topology
namespace Selection

theorem barrier18_log_limit :
    Tendsto (fun k : ℝ => 1/(1+2*log k)) atTop (𝓝 0) := by
  have hg : Tendsto (fun k : ℝ => 1+2*log k) atTop atTop :=
    tendsto_atTop_mono (fun k => le_add_of_nonneg_left zero_le_one)
      (tendsto_log_atTop.const_mul_atTop (by norm_num : (0:ℝ) < 2))
  simpa only [one_div] using hg.inv_tendsto_atTop

theorem barrier18_ratio_limit :
    Tendsto (fun k : ℝ => k/(1+k^2)) atTop (𝓝 0) := by
  have h : Tendsto (fun k : ℝ => 1/k) atTop (𝓝 0) := by
    simpa only [one_div] using (tendsto_inv_atTop_zero (𝕜 := ℝ))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h ?_ ?_
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with k hk
    exact div_nonneg hk.le (by positivity)
  filter_upwards [eventually_gt_atTop (0:ℝ)] with k hk
  rw [div_le_div_iff₀ (by positivity) hk]
  nlinarith

theorem barrier18_L_speed :
    Tendsto (fun k => k*(bin18Lambda-barrier18L k)) atTop (𝓝 0) := by
  have hh := (barrier18_log_limit.add barrier18_ratio_limit).const_mul (barrier18C/log 2)
  rw [add_zero,mul_zero] at hh
  apply hh.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with k hk
  dsimp only [barrier18L]
  rw [sub_sub_cancel,mul_left_comm k,mul_add k,←mul_div_assoc k,mul_one_div,
    div_self hk.ne',←mul_div_assoc k,mul_one]

theorem barrier18_L_limit : Tendsto barrier18L atTop (𝓝 bin18Lambda) := by
  have hh := (tendsto_const_nhds (x := bin18Lambda)).sub
    (barrier18_L_speed.mul (tendsto_inv_atTop_zero (𝕜 := ℝ)))
  rw [zero_mul,sub_zero] at hh
  apply hh.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with k hk
  rw [mul_right_comm,mul_inv_cancel₀ hk.ne',one_mul,sub_sub_cancel]

end Selection
