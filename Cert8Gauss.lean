import Mathlib.Data.Complex.ExponentialBounds
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! The growth of a lifted Chebyshev term on a complex circle
is controlled by an elementary Gaussian inequality. -/
noncomputable section
open Real
namespace Selection

theorem cert8_gauss {i d : ℕ} (hi : i ≤ 384) (hd : 7808 ≤ d) {a c : ℝ}
    (ha : 0 ≤ a) (he : c^2 = a*(2-a)) :
    c^d * a^i ≤ 10^5 := by
  have hi' : (i:ℝ) ≤ 384 := by exact_mod_cast hi
  have hd' : (7808:ℝ) ≤ d := by exact_mod_cast hd
  let u := a-1
  have h1 : c^2 ≤ exp (-(u^2)) := by
    apply le_trans _ (Real.add_one_le_exp _)
    unfold u
    nlinarith only [he]
  have h2 : a ≤ exp u := by
    apply le_trans _ (Real.add_one_le_exp _)
    unfold u
    linarith
  have h3 : (d:ℝ) * -(u^2)+2*((i:ℝ)*u) ≤ 20 := by
    have hj : (i:ℝ)^2 ≤ 384^2 := pow_le_pow_left₀ (Nat.cast_nonneg i) hi' _
    have hh := mul_le_mul_of_nonneg_right hd' (sq_nonneg u)
    nlinarith only [hh,hj,sq_nonneg (7808*u-i)]
  have h4 : exp 20 ≤ (10:ℝ)^5 * 10^5 := by
    have hh : exp 1 ≤ 3 := by linarith only [Real.exp_one_lt_d9]
    rw [show (20:ℝ) = (↑(20:ℕ):ℝ)*1 by norm_num,Real.exp_nat_mul]
    exact (pow_le_pow_left₀ (exp_pos _).le hh _).trans (by norm_num)
  have h : (c^d * a^i)^2 ≤ ((10:ℝ)^5)^2 := by
    rw [mul_pow,← pow_mul,mul_comm d,pow_mul]
    apply le_trans (mul_le_mul (pow_le_pow_left₀ (sq_nonneg _) h1 d)
      (pow_le_pow_left₀ (pow_nonneg ha i) (pow_le_pow_left₀ ha h2 i) 2)
      (sq_nonneg _) (by positivity))
    rw [← exp_nat_mul,← exp_nat_mul,← exp_nat_mul,← exp_add,Nat.cast_ofNat]
    exact ((exp_le_exp.mpr h3).trans h4).trans_eq (by norm_num)
  nlinarith only [h]

theorem cert8_growth {i d : ℕ} (hi : i ≤ 384) (hd : 7808 ≤ d) {a b c r : ℝ}
    (ha : 0 ≤ a) (hr : 0 < r)
    (he : c^2 = a*b) (hs : a+b = 2*r) :
    c^d * a^i ≤ 10^5*r^(d+i) := by
  have h : (c/r)^2 = a/r*(2-a/r) := by
    rw [div_pow,he,show b = 2*r-a by linarith only [hs]]
    rw [show 2-a/r = (2*r-a)/r by rw [sub_div,mul_div_cancel_right₀ _ hr.ne'],
      div_mul_div_comm,pow_two]
  have hp := cert8_gauss hi hd (div_nonneg ha hr.le) h
  rw [div_pow,div_pow,div_mul_div_comm,← pow_add,div_le_iff₀ (pow_pos hr _)] at hp
  exact hp

end Selection
