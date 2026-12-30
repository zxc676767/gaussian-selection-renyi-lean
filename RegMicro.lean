import RegTail
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-! Small first displacements at low order force a large second
exponent. This calculation does not require the regularity inequality. -/
noncomputable section
open Real Set
namespace Selection

theorem reg_micro_exp : (3.66:ℝ) ≤ exp 1.3 := by
  apply le_trans _ (SharpGap.pade_exp _)
  norm_num [SharpGap.num,SharpGap.den]

theorem reg_micro_lower {z : ℝ} (hz : 0 < z) (hu : z ≤ 1.3) :
    0.558*z ≤ 1-exp (-z) := by
  have ht := convexOn_exp.2 (mem_univ (-1.3:ℝ)) (mem_univ (0:ℝ))
    (show 0 ≤ z/(13/10) by positivity) (show 0 ≤ 1-z/(13/10) by linarith)
    (by ring : z/(13/10)+(1-z/(13/10)) = 1)
  simp only [smul_eq_mul,mul_zero,add_zero,exp_zero,mul_one,
    show z/(13/10)*(-1.3) = -z by ring] at ht
  have he : exp (-1.3) ≤ 0.274 := by
    rw [exp_neg,← one_div,div_le_iff₀ (exp_pos _)]
    linarith only [reg_micro_exp]
  linarith only [ht,hz,mul_le_mul_of_nonneg_left he hz.le]

theorem reg_micro_order {β x y p q : ℝ} (hb : 0 < β) (hb' : β ≤ 0.1)
    (hx : 0 < x) (hx' : x ≤ 0.005) (hy : 0 < y)
    (hp : 0 < p) (hp' : p ≤ 1.28*x) (hq : 16 ≤ q) (hyq : y^2 ≤ 3*q)
    (hs : 1-exp (-(β*q)) = y/x*(exp (β*p)-1)) :
    1.3 < β*q := by
  have hq0 : 0 < q := by linarith only [hq]
  have hz := mul_pos hb hq0
  have hy' : y ≤ 0.434*q := by
    by_contra! h
    linarith only [hyq,mul_le_mul_of_nonneg_right hq hq0.le,hq0,
      mul_pos (sub_pos.mpr h) (show 0 < y+0.434*q by positivity)]
  have ht : β*p ≤ 0.00064 := by
    linarith only [mul_le_mul_of_nonneg_right hb' hp.le,hp',hx']
  have hE := mul_le_mul_of_nonneg_right (add_one_le_exp (-(β*p))) (exp_pos (β*p)).le
  rw [← exp_add,neg_add_cancel,exp_zero] at hE
  have h1 : exp (β*p) ≤ 1.001 := by
    linarith only [hE,mul_le_mul_of_nonneg_right ht (exp_pos (β*p)).le]
  have h2 : exp (β*p)-1 ≤ 1.001*β*(1.28*x) := by
    linarith only [hE,mul_le_mul_of_nonneg_left h1 (mul_pos hb hp).le,
      mul_le_mul_of_nonneg_left hp' hb.le]
  by_contra! hbad
  have hl := reg_micro_lower hz hbad
  rw [hs] at hl
  have h3 := hl.trans (mul_le_mul_of_nonneg_left h2 (div_pos hy hx).le)
  rw [show y/x*(1.001*β*(1.28*x)) = 1.001*1.28*β*y by field_simp; ring] at h3
  linarith only [h3,mul_le_mul_of_nonneg_left hy' hb.le,hz]

theorem reg_micro_growth {β q : ℝ} (hb' : β ≤ 0.1) (hq : 16 ≤ q) :
    3000*q^2 ≤ exp ((1-β)*q) := by
  have hq0 : 0 < q := by linarith only [hq]
  have hu := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2.7)
    (show 2.7 ≤ exp 1 by linarith [exp_one_gt_d9]) 14
  rw [← exp_nat_mul] at hu
  norm_num at hu
  have he : 3000*(16:ℝ)^2 ≤ exp 14 := by linarith only [hu]
  have hh : q/16 ≤ exp (((1-β)*q-14)/2) := by
    linarith only [add_one_le_exp (((1-β)*q-14)/2),hq,mul_le_mul_of_nonneg_right hb' hq0.le]
  have ht := mul_le_mul he (pow_le_pow_left₀ (by positivity) hh 2) (by positivity) (exp_pos _).le
  rw [sq (exp _),← exp_add,← exp_add,
    show 14 + (((1-β)*q-14)/2+((1-β)*q-14)/2) = (1-β)*q by ring] at ht
  linarith only [ht]

theorem reg_micro_cost {β q y S V Λ : ℝ} (hb : 0 < β) (hb' : β ≤ 0.1)
    (hq : 16 ≤ q) (hz : 1.3 ≤ β*q) (hy : 0 < y) (hS : 0 < S)
    (hV : 0 < V) (hΛ : 0 < Λ) (hD : 0.9 ≤ Λ*S)
    (he : β*y = Λ*(1-exp (-(β*q)))) (hyV : y*V ≤ 2*q) :
    50*q^2 ≤ exp ((1-β)*q)*(S*exp (β*q)/V-Λ*S) := by
  have hh := mul_le_mul reg_micro_exp (add_one_le_exp (β*q-1.3))
    (by linarith only [hz]) (exp_pos _).le
  rw [← exp_add, add_sub_cancel] at hh
  have hg : 1.02*β*y*V ≤ exp (β*q)-1 := by
    linarith only [hh,hz,mul_le_mul_of_nonneg_left hyV hb.le]
  have hL : 1.02*Λ*V ≤ exp (β*q) := by
    apply le_of_mul_le_mul_left _ (mul_pos hb hy)
    have ht : β*y*exp (β*q) = Λ*(exp (β*q)-1) := by
      rw [he,mul_assoc,sub_mul,← exp_add,neg_add_cancel,exp_zero,one_mul]
    rw [ht]
    linarith only [mul_le_mul_of_nonneg_left hg hΛ.le]
  have hA : 0.018 ≤ S*exp (β*q)/V-Λ*S := by
    rw [le_sub_iff_add_le,le_div_iff₀ hV]
    linarith only [mul_le_mul_of_nonneg_left hL hS.le,mul_le_mul_of_nonneg_right hD hV.le]
  linarith only [mul_le_mul (reg_micro_growth hb' hq) hA (by norm_num) (exp_pos _).le,sq_nonneg q]

end Selection
