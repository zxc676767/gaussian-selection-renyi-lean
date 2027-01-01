import Seed18Near
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-! A lower tangent at order one, uniform over laws including the boundary. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n : ℕ} {p q : Fin n → ℝ} {a m : ℝ}

theorem grow18_continuous (n : ℕ) : Continuous (seed18Sum (n := n)) := by
  exact continuous_finset_sum _ (fun i _ => continuous_mul_log.comp (continuous_apply i))

theorem grow18_tangent {x : ℝ} (hx : 0 ≤ x) (ha : 1 < a) :
    x+(a-1)*(x*log x) ≤ x^a := by
  rcases hx.eq_or_lt with h|h
  · rw [←h,zero_rpow (by linarith : a ≠ 0)]
    simp
  have he : x^a = x * exp ((a-1)*log x) := by
    rw [rpow_def_of_pos h]
    conv_rhs => lhs; rw [←exp_log h]
    rw [←exp_add]
    congr 1
    ring
  rw [he]
  linarith only [mul_le_mul_of_nonneg_left (add_one_le_exp ((a-1)*log x)) h.le]

theorem grow18_floor (hp : Law p) (ha : 1 < a) :
    1 + (a-1)*seed18Sum p ≤ seed18Moment p a := by
  have h := Finset.sum_le_sum (s := Finset.univ) (fun i _ => grow18_tangent (hp.1 i) ha)
  rwa [Finset.sum_add_distrib,hp.2,←Finset.mul_sum] at h

theorem grow18_ceiling (hq : Law q) (hm : seed18Sum q < m) :
    ∀ᶠ a in 𝓝[>] (1:ℝ), seed18Moment q a < 1 + (a-1)*m := by
  have ht := ((hasDerivAt_iff_tendsto_slope.mp (seed18_diff hq)).mono_left
    (nhdsGT_le_nhdsNE 1)).eventually (Iio_mem_nhds hm)
  filter_upwards [ht,self_mem_nhdsWithin] with a ha he
  change 1 < a at he
  rw [slope_def_field,show seed18Moment q 1 = 1 by simp [seed18Moment,hq.2]] at ha
  linarith only [(div_lt_iff₀ (sub_pos.mpr he)).mp ha]

theorem grow18_strict (hp : Law p) (hq : Law q) (ha : 1 < a)
    (hm : m ≤ seed18Sum p) (hu : seed18Moment q a < 1+(a-1)*m) :
    entropy a p < entropy a q := by
  have h : seed18Moment q a < seed18Moment p a :=
    (hu.trans_le (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left hm (sub_nonneg.mpr ha.le)))).trans_le (grow18_floor hp ha)
  rw [entropy,entropy,div_eq_mul_inv,div_eq_mul_inv]
  exact mul_lt_mul_of_neg_right (log_lt_log (power_sum_pos hq a) h)
    (inv_lt_zero.mpr (sub_neg.mpr ha))

end Selection
