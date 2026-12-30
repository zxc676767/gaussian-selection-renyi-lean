import Mathlib.Data.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! A logarithmic chord for a final gap with one middle label. -/
noncomputable section
open Real Set
namespace Profiles

theorem single_log_gap {x y : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hxy : 21/4 < x+y) (hy' : y ≤ 4.63) :
    log (1+y/x) < 0.6*y := by
  let r := 100*y/463
  have hr : 0 < r := div_pos (by positivity) (by norm_num)
  have hu : r ≤ 1 := (div_le_iff₀ (by norm_num : (0:ℝ)<463)).mpr (by linarith)
  have hl := strictConcaveOn_log_Ioi.concaveOn.2
    (show (1:ℝ) ∈ Ioi 0 by norm_num)
    (show ((2:ℝ)^4)⁻¹ ∈ Ioi 0 by norm_num)
    (sub_nonneg.mpr hu) hr.le (sub_add_cancel 1 r)
  simp only [smul_eq_mul,log_one,mul_zero,zero_add,log_inv,log_pow] at hl
  have hpos : 0 < (1-r)*1 + r*((2:ℝ)^4)⁻¹ :=
    add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr hu) zero_le_one) (by positivity)
  have he : (1+y/x)⁻¹ = x/(x+y) := by
    rw [show 1+y/x=(x+y)/x by field_simp, inv_div]
  have hs : (1-r)*1 + r*((2:ℝ)^4)⁻¹ ≤ (1+y/x)⁻¹ := by
    rw [he,le_div_iff₀ (add_pos hx hy)]
    rw [show ((2:ℝ)^4)⁻¹ = 1/16 by norm_num]
    unfold r
    linarith only [hy, mul_lt_mul_of_pos_right hxy hy]
  have ht := hl.trans (log_le_log hpos hs)
  rw [log_inv] at ht
  norm_num at ht
  unfold r at ht
  rw [show (0.6:ℝ) = 3/5 by norm_num]
  linarith only [ht,hy,mul_lt_mul_of_pos_right log_two_lt_d9 hy]

theorem single_gap {x y q β d A : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hxy : 21/4 < x+y) (hy' : y ≤ 4.63) (hq : 5*y-y^2/3 ≤ q)
    (hb : β ≤ 1/4) (hd : 0 < d) (hA : d/√(1+0.54*q) ≤ A) :
    (1+y/x)^2*d < Real.exp ((1-β)*q)*A := by
  have hq' : 3.45*y ≤ q := by linarith [mul_le_mul_of_nonneg_left hy' hy.le]
  have hq0 : 0 < q := by linarith
  have hc : 0 < 1+0.54*q := by positivity
  have hs := sqrt_pos.mpr hc
  have h : (1+y/x)^2 * √(1+0.54*q) < exp ((1-β)*q) := by
    rw [← log_lt_iff_lt_exp (by positivity), log_mul (by positivity) hs.ne',
      log_pow, log_sqrt hc.le, Nat.cast_two]
    linarith [single_log_gap hx hy hxy hy',log_le_sub_one_of_pos hc,
      mul_le_mul_of_nonneg_right hb hq0.le]
  apply lt_of_lt_of_le _ (mul_le_mul_of_nonneg_left hA (exp_pos _).le)
  rw [← mul_div_assoc, lt_div_iff₀ hs, mul_right_comm _ d]
  exact mul_lt_mul_of_pos_right h hd

end Profiles
