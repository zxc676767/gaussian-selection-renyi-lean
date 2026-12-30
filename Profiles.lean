import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Analysis.Calculus.Deriv.Pow

namespace Profiles
open Real

noncomputable def B (t : ℝ) := 1 + (t - 1) * exp t
noncomputable def X (u t : ℝ) := exp t * t ^ 2 * (u - t)
noncomputable def F (a t : ℝ) := 2 + a * (1 + t/2) - t^2/3

theorem derivB (t : ℝ) : HasDerivAt B (t * exp t) t := by
  unfold B
  convert (((hasDerivAt_id' t).sub_const 1).mul (Real.hasDerivAt_exp t)).const_add 1
    using 1
  ring

theorem derivX (a t : ℝ) :
    HasDerivAt (X (3 + 3*a/2)) (3*t*exp t * F a t) t := by
  unfold X F
  convert ((Real.hasDerivAt_exp t).mul ((hasDerivAt_id' t).pow 2)).mul
    ((hasDerivAt_id' t).const_sub (3 + 3*a/2)) using 1
  ring

theorem smallExp (δ : ℝ) (h : 0 ≤ δ) (d : δ ≤ 0.255) : exp δ ≤ 1.30 := by
  have hi : exp (δ/8) ≤ 1 / (1 - δ/8) :=
    Real.exp_bound_div_one_sub_of_interval (by linarith) (by linarith)
  have hj : exp (δ/8) ≤ 8000/7745 := by
    apply hi.trans
    apply (div_le_iff₀ (by linarith : 0 < 1 - δ/8)).mpr
    linarith
  calc
    exp δ = exp (8 * (δ/8)) := by ring_nf
    _ = exp (δ/8) ^ 8 := by simpa using Real.exp_nat_mul (δ/8) 8
    _ ≤ (8000/7745 : ℝ) ^ 8 := pow_le_pow_left₀ (exp_pos _).le hj _
    _ ≤ 1.30 := by norm_num

theorem gap (q δ : ℝ) (hq : 1.46 ≤ q) (hd : 0 ≤ δ) (hu : δ ≤ 0.255) :
    0.542 * (q + δ) + 1.345 < 4*q / (1 + (1+δ/q)*exp δ) := by
  have hq' : 0 < q := by linarith
  have ht : 1 + δ/q ≤ 1.175 := by
    have h : δ/q ≤ 0.175 := (div_le_iff₀ hq').mpr (by linarith)
    linarith
  have hprod := mul_le_mul ht (smallExp δ hd hu) (exp_pos δ).le (by norm_num)
  apply (lt_div_iff₀ (by positivity : 0 < 1 + (1+δ/q)*exp δ)).mpr
  have h := mul_le_mul_of_nonneg_left hprod
    (show 0 ≤ 0.542 * (q + δ) + 1.345 by positivity)
  linarith

/-- Curvature comparison for the reaction term, with y=s*h/r^2 and v=q*r/h^2. -/
theorem barrier (h y v : ℝ) (hh : 0 < h) (hh' : h ≤ 1/2)
    (hy : 0 < y) (hy' : y ≤ 1) :
    1 + y*h*(-11 + 9*v - 3*v^2 + 2*y) < 2*(1-h) := by
  have hn : -11 + 9*v - 3*v^2 + 2*y < 0 := by
    nlinarith [sq_nonneg (v - 3/2)]
  have hneg := mul_neg_of_pos_of_neg (mul_pos hy hh) hn
  linarith

end Profiles

