import Osc9Function
import Osc9Pattern
noncomputable section
open Real Set Filter
namespace Selection

theorem osc9_cont (a b c : ℝ) : Continuous (osc9F a b c) := by
  have hr : Continuous wr9R := continuous_iff_continuousAt.mpr fun z => (wr9_R_diff z).continuousAt
  have hq : Continuous millsQ := continuous_iff_continuousAt.mpr fun z => (millsQ_deriv z).continuousAt
  exact ((hr.add continuous_const).add (continuous_const.mul wr9_lcont)).add (continuous_const.mul hq)

theorem osc9_limit (a b c : ℝ) : ∀ᶠ t in atTop, 0 < osc9F a b c t := by
  filter_upwards [eventually_ge_atTop (5+|a|+|b|+|c|)] with t ht
  let u := millsL t
  let v := millsV t
  have hu : 5+|a|+|b|+|c| < u :=
    ht.trans_lt (lt_add_of_pos_right _ (gaussianOmega_pos t))
  have hu1 : 1 < u := by linarith only [hu,abs_nonneg a,abs_nonneg b,abs_nonneg c]
  have hu0 : 0 < u := millsL_pos t
  have hv : v < 1 := millsV_lt_one t
  have hv' : 0 < v := millsV_pos t
  have hs : 1 < u^2 := one_lt_pow₀ hu1 (by decide)
  have hu2 : u ≤ u^2 := by nlinarith only [hu1]
  have ha : -( |a| * u^2) ≤ a := by
    linarith only [neg_abs_le a, mul_le_mul_of_nonneg_left hs.le (abs_nonneg a)]
  have hb : -( |b| * u^2) ≤ b*u := by
    linarith only [mul_le_mul_of_nonneg_right (neg_abs_le b) hu0.le,
      mul_le_mul_of_nonneg_left hu2 (abs_nonneg b)]
  have hc : -( |c| * u^2) ≤ c*millsQ t := by
    have hq : millsQ t ≤ u^2 := sub_le_self _ hv'.le
    linarith only [mul_le_mul_of_nonneg_right (neg_abs_le c) (millsQ_pos t).le,
      mul_le_mul_of_nonneg_left hq (abs_nonneg c)]
  have hr : (|a|+|b|+|c|)*u^2 < wr9R t := by
    rw [wr9R,lt_div_iff₀ (millsL_pos t)]
    change _ * u < (u^2)^2-4*u^2*v+u^2+v^2-v
    linarith only [mul_lt_mul_of_pos_right hu (pow_pos hu0 3),
      mul_lt_mul_of_pos_right hv (sq_pos_of_pos hu0),
      mul_lt_mul_of_pos_right hu1 (sq_pos_of_pos hu0),sq_nonneg v,hs,hv]
  change 0 < wr9R t + a + b*u + c*millsQ t
  linarith only [ha,hb,hc,hr]

theorem osc9_shape (a b c : ℝ) (hc : c ≤ 0) : Osc9Shape (osc9F a b c) :=
  fun _ _ _ _ => osc9_function a b c hc

end Selection
