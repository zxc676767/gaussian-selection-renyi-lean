import Run18QuantileLawIdentity

/-! Leading scales of the logarithmic inverse cdf and its Mills ratio. -/
noncomputable section
open Real Set Filter MeasureTheory ProbabilityTheory
open scoped Topology
namespace Selection

variable {k x : ℝ}

theorem quant18_top : Tendsto quant18H atTop atTop := by
  apply tendsto_atTop.mpr
  intro a
  filter_upwards [quant18_bot.eventually (eventually_le_atBot (-a))] with k hk
  have h : 0 < quant18Y k + quant18H k := millsL_pos _
  linarith only [hk,h]

theorem quant18_rel :
    Tendsto (fun k => quant18Y k / quant18H k) atTop (𝓝 (-1)) := by
  have ht := ((millsL_left_limit.comp quant18_bot).mul quant18_top.inv_tendsto_atTop).sub_const 1
  rw [zero_mul,zero_sub] at ht
  apply ht.congr'
  filter_upwards with k
  change (quant18Y k + quant18H k) * (quant18H k)⁻¹ - 1 = _
  rw [add_mul,mul_inv_cancel₀ (quant18_positive k).ne',add_sub_cancel_right,div_eq_mul_inv]

theorem quant18_log_small :
    Tendsto (fun k => log (quant18H k) / (quant18H k)^2) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    quant18_top.inv_tendsto_atTop ?_ ?_
  · filter_upwards [quant18_top.eventually (eventually_ge_atTop 1)] with k hk
    exact div_nonneg (log_nonneg hk) (sq_nonneg _)
  filter_upwards with k
  have hp := quant18_positive k
  rw [Pi.inv_apply,div_le_iff₀ (pow_pos hp 2),sq,←mul_assoc,inv_mul_cancel₀ hp.ne',one_mul]
  exact (log_le_sub_one_of_pos hp).trans (sub_le_self _ zero_le_one)

theorem quant18_ratio : Tendsto quant18Ratio atTop (𝓝 1) := by
  have h1 := quant18_rel.pow 2
  have h2 := (quant18_top.inv_tendsto_atTop.pow 2).const_mul (log (2*π))
  have h3 := quant18_log_small.const_mul 2
  have ht := ((h1.add h2).add h3).inv₀ (by norm_num)
  norm_num at ht
  apply ht.congr'
  filter_upwards [eventually_gt_atTop 0] with k hk
  unfold quant18Ratio
  rw [div_pow,←div_eq_mul_inv,←mul_div_assoc,←add_div,←add_div,inv_div,quant18_log hk]

end Selection
