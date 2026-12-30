import NormalLogTail
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-! The translated Gaussian reverse hazard has an exact right-tail integral.
The derivative's sign and the limiting primitive give integrability directly. -/
noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace Selection

theorem mills_tail_primitive (y t : ℝ) :
    HasDerivAt (fun u => -normalLoss (u-y)) (gaussianOmega (t-y)) t := by
  simpa only [Function.comp_def, mul_one, neg_neg] using
    ((normalLoss_deriv (t-y)).comp t ((hasDerivAt_id' t).sub_const y)).neg

theorem mills_tail_limit (y : ℝ) :
    Tendsto (fun t => -normalLoss (t-y)) atTop (𝓝 0) := by
  have ht : Tendsto (fun t : ℝ => t - y) atTop atTop := by
    apply tendsto_atTop.2
    intro b
    filter_upwards [eventually_ge_atTop (b+y)] with t ht
    exact le_sub_iff_add_le.mpr ht
  simpa only [Function.comp_def, neg_zero] using (normalLoss_tendsto.comp ht).neg

theorem mills_tail_integrable (a y : ℝ) :
    IntegrableOn (fun t => gaussianOmega (t-y)) (Set.Ioi a) :=
  integrableOn_Ioi_deriv_of_nonneg' (fun t _ => mills_tail_primitive y t)
    (fun _ _ => (gaussianOmega_pos _).le) (mills_tail_limit y)

theorem mills_tail_integral (a y : ℝ) :
    (∫ t in Set.Ioi a, gaussianOmega (t-y)) = normalLoss (a-y) := by
  have h := integral_Ioi_of_hasDerivAt_of_tendsto'
    (fun t _ => mills_tail_primitive y t) (mills_tail_integrable a y) (mills_tail_limit y)
  simpa only [zero_sub, neg_neg] using h

end Selection
