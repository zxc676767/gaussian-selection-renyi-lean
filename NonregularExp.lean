import PadeExp
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! Exact exponential barriers for the nonregular region of Theorem 180. -/
noncomputable section
open Real
namespace Profiles

theorem exp_small_test : (19:ℝ)/8 < exp (7/8) := by
  refine lt_of_lt_of_le ?_ (SharpGap.pade_exp _)
  norm_num [SharpGap.num, SharpGap.den]

theorem exp_unit_test : (27:ℝ)/10 < exp 1 := by
  refine lt_of_lt_of_le ?_ (SharpGap.pade_exp _)
  norm_num [SharpGap.num, SharpGap.den]

theorem exp_back_test : (289:ℝ)/512 < exp (-0.57) := by
  refine lt_of_lt_of_le ?_ (SharpGap.pade_exp _)
  norm_num [SharpGap.num, SharpGap.den]

theorem nonreg_tangent {q : ℝ} (hq : 0 ≤ q) :
    √(1+11*q) < 2 * exp (7*q/12) := by
  rw [Real.sqrt_lt (by positivity) (by positivity), mul_pow, sq (exp _),
    ← exp_add]
  have h := mul_le_mul_of_nonneg_left (add_one_le_exp (7*q/12+7*q/12-7/8))
    (exp_pos (7/8)).le
  rw [← exp_add, add_sub_cancel] at h
  have ht := mul_lt_mul_of_pos_right exp_small_test
    (show 0 < 7*q/12+7*q/12-7/8+1 by linarith)
  linarith

theorem nonreg_first {q r : ℝ} (hq : 0 < q) (hr : 0 < r) (hb : 12*r ≤ q) :
    (1+r)^2 * √(1+11*q) < 2 * exp (3*q/4) := by
  have h : (1+r)^2 ≤ exp (r+r) := by
    rw [exp_add, ← sq]
    exact pow_le_pow_left₀ (by positivity) (by linarith [add_one_le_exp r]) 2
  refine lt_of_lt_of_le (mul_lt_mul' h (nonreg_tangent hq.le) (by positivity) (exp_pos _)) ?_
  rw [mul_left_comm, ← exp_add]
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith)) (by norm_num)

theorem nonreg_middle {q b c : ℝ} (hb : 4 ≤ b) (hq : b ≤ q) (_hc : 0 < c)
    (he : c^2 * (1 + 11*b) < 4 * exp (3*b/2)) :
    c * √(1+11*q) < 2 * exp (3*q/4) := by
  have hx := add_one_le_exp (3*(q-b)/2)
  have ht : 1 + 11*q ≤ (1 + 11*b)*exp (3*(q-b)/2) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hx (by linarith : 0 ≤ 1+11*b))
    nlinarith [mul_nonneg (sub_nonneg.mpr hb) (sub_nonneg.mpr hq)]
  apply lt_of_pow_lt_pow_left₀ 2 (by positivity)
  rw [mul_pow, sq_sqrt (by linarith), mul_pow, sq (exp _), ← exp_add]
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left ht (sq_nonneg c)) ?_
  rw [← mul_assoc]
  refine (mul_lt_mul_of_pos_right he (exp_pos _)).trans_eq ?_
  rw [mul_assoc, ← exp_add]
  ring_nf

theorem nonreg_four {q : ℝ} (hq : 4 ≤ q) :
    4 * √(1+11*q) < 2 * exp (3*q/4) := by
  apply nonreg_middle le_rfl hq (by norm_num)
  rw [show (3:ℝ)*4/2 = 6 * (1:ℝ) by norm_num, ← Nat.cast_ofNat (n := 6), exp_nat_mul]
  have h := pow_le_pow_left₀ (by norm_num) exp_unit_test.le 6
  linarith

theorem nonreg_seven {q : ℝ} (hq : 7 ≤ q) :
    25 * √(1+11*q) < 2 * exp (3*q/4) := by
  apply nonreg_middle (by norm_num) hq (by norm_num)
  have h := pow_le_pow_left₀ (by norm_num) exp_unit_test.le 10
  rw [← exp_nat_mul] at h
  norm_num at h
  linarith [exp_le_exp.mpr (show (10:ℝ) ≤ 3*7/2 by norm_num)]

theorem nonreg_cubic {q : ℝ} (hq : 10.5 ≤ q) :
    4*q^3 < 2 * exp (3*q/4) := by
  have h0 := pow_le_pow_left₀ (by norm_num) exp_unit_test.le 7
  rw [← exp_nat_mul] at h0
  norm_num at h0
  have he := mul_lt_mul_of_pos_left exp_small_test (exp_pos 7)
  rw [← exp_add] at he
  have ht : 4*(10.5:ℝ)^3 < 2 * exp (7+7/8) := by linarith
  have hl : 2*q/21 ≤ exp ((q-10.5)/4) := by linarith [add_one_le_exp ((q-10.5)/4)]
  have hf : 0 < 2*q/21 := by linarith
  have hd := mul_lt_mul_of_lt_of_le_of_nonneg_of_pos ht
    (pow_le_pow_left₀ hf.le hl 3) (by positivity) (by positivity)
  rw [← exp_nat_mul, mul_assoc 2, ← exp_add] at hd
  norm_num at hd
  ring_nf at hd ⊢
  exact hd

end Profiles
