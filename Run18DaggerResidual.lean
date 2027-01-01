import Run18DaggerUnique
import Run18FloorRough

/-! Explicit support bounds with the logarithmic correction. -/
noncomputable section
open Real
namespace Selection

theorem dagger18_residual {z b S r : ℝ} (hb : 0 < b) (hs : 0 < S) (hr : 0 < r)
    (he : b*S^2 ≤ z) (hc : r ≤ S*√(2*π)*exp (S^2/2)) :
    2*b*log r ≤ z + b*log (2*π*z/b) := by
  have hl := log_le_log hr hc
  rw [log_mul (by positivity) (exp_pos _).ne',log_exp] at hl
  have hh := (le_div_iff₀ hb).mpr ((mul_comm _ _).trans_le he)
  have hh' : (S*√(2*π))^2 ≤ 2*π*z/b := by
    rw [mul_pow,sq_sqrt (by positivity),mul_comm (S^2),mul_div_assoc]
    exact mul_le_mul_of_nonneg_left hh (by positivity)
  have hx := log_le_log (by positivity) hh'
  rw [log_pow] at hx
  push_cast at hx
  linarith only [he,mul_le_mul_of_nonneg_left hl hb.le,mul_le_mul_of_nonneg_left hx hb.le]

theorem dagger18_rough {z b S r : ℝ} (hb : 0 < b) (hs : 0 < S) (hr : 0 < r)
    (he : b*S^2 ≤ z) (hc : r ≤ S*√(2*π)*exp (S^2/2)) :
    2*b*log r ≤ z + 6*√z*√b := by
  have hl := log_le_log hr hc
  have ht : 0 < S*√(2*π) := by positivity
  rw [log_mul ht.ne' (exp_pos _).ne',log_exp] at hl
  have h := (log_le_sub_one_of_pos ht).trans (sub_le_self _ zero_le_one)
  have hk := h.trans (mul_le_mul_of_nonneg_left floor18_normal.1 hs.le)
  have hm := sqrt_le_sqrt he
  rw [sqrt_mul hb.le,sqrt_sq hs.le] at hm
  have hv : b*S ≤ √z*√b := by
    have hu := mul_le_mul_of_nonneg_right hm (sqrt_nonneg b)
    rw [mul_comm (√b*S),←mul_assoc,Real.mul_self_sqrt hb.le] at hu
    exact hu
  linarith only [he,hv,mul_le_mul_of_nonneg_left hl hb.le,mul_le_mul_of_nonneg_left hk hb.le]

end Selection
