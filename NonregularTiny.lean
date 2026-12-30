import NonregularExp
import ChordRatio

/-! Excluding a small first gap. The reverse exponential comparison
is reduced to an exact polynomial inequality on [0,2]. -/
noncomputable section
open Real
namespace Profiles

theorem nonreg_two_test {z : ℝ} (hz : 0 < z) (hz' : z ≤ 2) :
    0.41*z ≤ 1 - exp (-z) := by
  rw [le_sub_comm,exp_neg, ← one_div, div_le_iff₀ (exp_pos _)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (SharpGap.pade_exp z)
    (show 0 ≤ 1-0.41*z by linarith))
  rw [← mul_div_assoc, le_div_iff₀ (SharpGap.den_pos z)]
  unfold SharpGap.den SharpGap.num
  have h2 := mul_le_mul_of_nonneg_left hz' hz.le
  have h3 := mul_le_mul_of_nonneg_left hz' (sq_nonneg z)
  have h4 := mul_le_mul_of_nonneg_left hz' (pow_pos hz 3).le
  linarith

theorem nonreg_betaq {x y β p q : ℝ} (hx : 0 < x) (hx' : x ≤ 0.1)
    (hy : 0 < y) (hq : 4*y ≤ q) (hb : 0 < β) (hb' : β ≤ 1/4)
    (hp : 0 < p) (hp' : p ≤ 1.55*x)
    (hs : 1 - exp (-(β*q)) = y/x * (exp (β*p) - 1)) : 2 < β*q := by
  have ht : 0 < β*q := mul_pos hb (by linarith)
  by_contra! he
  have hh := nonreg_two_test ht he
  have hv := mul_le_mul_of_nonneg_right (add_one_le_exp (-(β*p))) (exp_pos (β*p)).le
  rw [add_mul, ← exp_add, neg_add_cancel,exp_zero] at hv
  have h0 : β*p ≤ 0.04 := by nlinarith
  have hu : exp (β*p) - 1 ≤ 1.05*β*p := by
    nlinarith [mul_le_mul_of_nonneg_right h0 (exp_pos (β*p)).le,
      mul_nonneg (mul_pos hb hp).le (sub_nonneg.mpr (show exp (β*p) ≤ 1.05 by
        nlinarith [mul_le_mul_of_nonneg_right h0 (exp_pos (β*p)).le]))]
  rw [hs] at hh
  have hw : 0.41*(β*q) ≤ y/x * (1.05*β*(1.55*x)) :=
    hh.trans (mul_le_mul_of_nonneg_left
      (hu.trans (mul_le_mul_of_nonneg_left hp' (by positivity))) (by positivity))
  rw [show y/x * (1.05*β*(1.55*x)) = y * (1.05*β*1.55) by field_simp; ring] at hw
  linarith [mul_le_mul_of_nonneg_left hq hb.le, mul_pos hb hy]

theorem nonreg_tiny_A {y T β q Λ S : ℝ} (hy : 0 < y) (ht : 0 < T)
    (hs : 0 < S) (hb : 0 < β) (hd : 1 < Λ*S)
    (hz : 2 < β*q) (hT : y*T ≤ 2.5*q)
    (he : β*y = Λ*(1-exp (-(β*q)))) :
    0.2 ≤ S*exp (β*q)/T - Λ*S := by
  have hp := mul_le_mul_of_nonneg_left (add_one_le_exp (β*q-2)) (exp_pos 2).le
  rw [← exp_add,add_sub_cancel] at hp
  have hh : 7 < exp 2 := by
    have hl := pow_le_pow_left₀ (by norm_num) exp_unit_test.le 2
    rw [← exp_nat_mul] at hl
    norm_num at hl
    linarith
  have hl : 3*β*q < exp (β*q) - 1 := by
    linarith [mul_lt_mul_of_pos_right hh (show 0 < β*q-2+1 by linarith)]
  have e := congrArg (fun u => u*exp (β*q)) he
  dsimp only at e
  rw [mul_assoc Λ,sub_mul, ← exp_add,neg_add_cancel,exp_zero] at e
  have ha : 1.2*Λ*T < exp (β*q) := by
    apply lt_of_mul_lt_mul_left _ (mul_pos hb hy).le
    rw [e]
    have hl' : 0 < Λ := pos_of_mul_pos_left (by linarith : 0 < Λ*S) hs.le
    linarith [mul_lt_mul_of_pos_left
      (show 1.2*β*y*T < exp (β*q)-1 by linarith [mul_le_mul_of_nonneg_left hT hb.le]) hl']
  rw [le_sub_iff_add_le,le_div_iff₀ ht]
  linarith [mul_lt_mul_of_pos_left ha hs, mul_lt_mul_of_pos_right hd ht]

end Profiles
