import Run18QuantileLawScale
import Run18QuantileLawZero

/-! The three asymptotic formulas in the inverse-tail expansion
and the leading slope, with the logarithmic constant retained. -/
noncomputable section
open Real Set Filter MeasureTheory ProbabilityTheory
open scoped Topology
namespace Selection

variable {k x : ℝ}

theorem quant18_slope_limit :
    Tendsto (fun k => √k * quant18Slope k) atTop (𝓝 1) := by
  have ht := quant18_ratio.sqrt
  rw [sqrt_one] at ht
  have hh := ht.inv₀ one_ne_zero
  rw [inv_one] at hh
  apply hh.congr'
  exact Eventually.of_forall quant18_hazard

theorem quant18_x_limit :
    Tendsto (fun k => quant18X k / √k) atTop (𝓝 2) := by
  have ht := (quant18_rel.const_mul (-2)).div quant18_slope_limit one_ne_zero
  rw [show (-2:ℝ)*(-1)/1 = 2 by norm_num] at ht
  apply ht.congr'
  filter_upwards [eventually_gt_atTop 0] with k hk using (quant18_x_scale hk).symm

theorem quant18_curve_limit :
    Tendsto (fun k => (√k)^3 * quant18Curve k) atTop (𝓝 (-1/2)) := by
  have ht := ((quant18_slope_limit.pow 3).const_mul (-1/2)).mul
    ((millsV_left_limit.comp quant18_bot).const_sub 1)
  simp only [one_pow,mul_one,sub_zero] at ht
  apply ht.congr'
  exact Eventually.of_forall fun k => (quant18_curve_scale k).symm

theorem quant18_product :
    Tendsto (fun k => quant18X k * (quant18H k / √2) - (2*k - log (4*π*k) + 1))
      atTop (𝓝 0) := by
  have ht := (((quant18_ratio.log one_ne_zero).neg).sub
    (millsV_left_limit.comp quant18_bot)).sub ((millsL_left_limit.comp quant18_bot).pow 2)
  simp only [log_one,neg_zero,zero_pow (by decide : 2 ≠ 0),sub_zero] at ht
  apply ht.congr'
  filter_upwards [eventually_gt_atTop 0] with k hk using (quant18_identity hk).symm

end Selection
