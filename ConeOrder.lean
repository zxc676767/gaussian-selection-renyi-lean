import NonregularTiny
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Data.Complex.ExponentialBounds

noncomputable section
open Real Set
namespace Profiles

theorem cone_exp : (4:ℝ) ≤ exp 1.4 := by
  rw [← Real.log_le_iff_le_exp (by norm_num : (0:ℝ)<4),show (4:ℝ)=2^2 by norm_num,log_pow]
  norm_num
  linarith [log_two_lt_d9]

theorem cone_order_lower {z : ℝ} (hz : 0 < z) (hu : z ≤ 1.4) :
    0.535*z ≤ 1-exp (-z) := by
  have ht := convexOn_exp.2 (mem_univ (-1.4:ℝ)) (mem_univ (0:ℝ))
    (show 0 ≤ z/(7/5) by positivity) (show 0 ≤ 1-z/(7/5) by linarith)
    (by ring : z/(7/5)+(1-z/(7/5)) = 1)
  simp only [smul_eq_mul,mul_zero,add_zero,exp_zero,mul_one,
    show z/(7/5)*(-1.4) = -z by ring] at ht
  have he : exp (-1.4) ≤ 1/4 := by
    rw [exp_neg,← one_div]
    exact one_div_le_one_div_of_le (by norm_num) cone_exp
  linarith [mul_le_mul_of_nonneg_left he hz.le]


theorem cone_order {x y β p q : ℝ} (hx : 0 < x) (hx' : x ≤ 0.1)
    (hy : 0 < y) (hq : 2.5*y ≤ q) (hb : 0 < β) (huq : 16 ≤ q)
    (hp : 0 < p) (hp' : p ≤ 1.31*x)
    (hs : 1 - exp (-(β*q)) = y/x * (exp (β*p) - 1)) : 1.4 < β*q := by
  have ht : 0 < β*q := mul_pos hb (by linarith)
  by_contra! he
  have hh := cone_order_lower ht he
  have hv := mul_le_mul_of_nonneg_right (add_one_le_exp (-(β*p))) (exp_pos (β*p)).le
  rw [add_mul, ← exp_add, neg_add_cancel,exp_zero] at hv
  have hb' : β ≤ 0.0875 := by nlinarith
  have h0 : β*p ≤ 0.012 := by nlinarith
  have hu : exp (β*p) - 1 ≤ 1.02*β*p := by
    nlinarith [mul_le_mul_of_nonneg_right h0 (exp_pos (β*p)).le,
      mul_nonneg (mul_pos hb hp).le (sub_nonneg.mpr (show exp (β*p) ≤ 1.02 by
        nlinarith [mul_le_mul_of_nonneg_right h0 (exp_pos (β*p)).le]))]
  rw [hs] at hh
  have hw : 0.535*(β*q) ≤ y/x * (1.02*β*(1.31*x)) :=
    hh.trans (mul_le_mul_of_nonneg_left
      (hu.trans (mul_le_mul_of_nonneg_left hp' (by positivity))) (by positivity))
  rw [show y/x * (1.02*β*(1.31*x)) = y * (1.02*β*1.31) by field_simp; ring] at hw
  linarith [mul_le_mul_of_nonneg_left hq hb.le, mul_pos hb hy]

theorem cone_final {y T β q Λ S : ℝ} (hy : 0 < y) (ht : 0 < T)
    (hs : 0 < S) (hb : 0 < β) (hd : 1 < Λ*S)
    (hz : 1.4 < β*q) (hT : y*T ≤ 2*q)
    (he : β*y = Λ*(1-exp (-(β*q)))) :
    0.05 ≤ S*exp (β*q)/T - Λ*S := by
  have hp := mul_le_mul_of_nonneg_left (add_one_le_exp (β*q-1.4)) (exp_pos 1.4).le
  rw [← exp_add,add_sub_cancel] at hp
  have hl : 2.1*β*q < exp (β*q) - 1 := by
    linarith [mul_le_mul_of_nonneg_right cone_exp (show 0 ≤ β*q-1.4+1 by linarith)]
  have e := congrArg (fun u => u*exp (β*q)) he
  dsimp only at e
  rw [mul_assoc Λ,sub_mul, ← exp_add,neg_add_cancel,exp_zero] at e
  have ha : 1.05*Λ*T < exp (β*q) := by
    apply lt_of_mul_lt_mul_left _ (mul_pos hb hy).le
    rw [e]
    have hl' : 0 < Λ := pos_of_mul_pos_left (by linarith : 0 < Λ*S) hs.le
    linarith [mul_lt_mul_of_pos_left
      (show 1.05*β*y*T < exp (β*q)-1 by linarith [mul_le_mul_of_nonneg_left hT hb.le]) hl']
  rw [le_sub_iff_add_le,le_div_iff₀ ht]
  linarith [mul_lt_mul_of_pos_left ha hs, mul_lt_mul_of_pos_right hd ht]

end Profiles
