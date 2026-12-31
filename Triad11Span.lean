import Triad11Range

noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

open Profiles
variable {β x y q : ℝ}

theorem triad11_exp_anchor : 7.2 ≤ exp 1.9875 := by
  rw [show (1.9875:ℝ) = 1+1+(-0.0125) by norm_num,exp_add,exp_add]
  have h := (show (2.71:ℝ) ≤ exp 1 by linarith only [exp_one_gt_d9])
  have hh := mul_le_mul h h (by norm_num) (exp_pos 1).le
  linarith only [mul_le_mul hh (add_one_le_exp (-0.0125)) (by norm_num)
    (mul_pos (exp_pos 1) (exp_pos 1)).le]

theorem triad11_chord_lower (hb : 0 < β) (hu : β ≤ 1/4)
    (hq : 3.36 ≤ q) (hv : q ≤ 9) (hx : 0 < x) (hy : 0 < y)
    (h : chordF β q ≤ (1+y/x)^2) : 1.12*exp (3*q/8) ≤ 1+y/x := by
  have hq0 : 0 < q := by linarith only [hq]
  have hz := mul_pos hb hq0
  have hz' : β*q ≤ 2.25 := by linarith only [mul_le_mul hu hv hq0.le (by norm_num)]
  have h1 : (1+β*q/7)^2 ≤ chordR (β*q) := by
    linarith only [chordR_lower hz,hz,mul_le_mul_of_nonneg_right hz' hz.le]
  have h2 : exp ((1-β)*q/2)*(1+β*q/7) ≤ 1+y/x := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,← exp_nat_mul,show (↑(2:ℕ):ℝ)*((1-β)*q/2) = (1-β)*q by push_cast;ring]
    exact (mul_le_mul_of_nonneg_left h1 (exp_pos _).le).trans h
  have h3 : 1.12 ≤ exp ((1/4-β)*q/2)*(1+β*q/7) := by
    have hh := mul_nonneg (sub_nonneg.mpr hu) hq0.le
    have hp := mul_le_mul_of_nonneg_right (add_one_le_exp ((1/4-β)*q/2))
      (show 0 ≤ 1+β*q/7 by positivity)
    linarith only [hp,mul_nonneg hh hz.le,hh,hq]
  apply le_trans _ h2
  rw [show (1-β)*q/2 = 3*q/8 + (1/4-β)*q/2 by ring,exp_add,mul_assoc,mul_comm 1.12]
  exact mul_le_mul_of_nonneg_left h3 (exp_pos _).le

theorem triad11_gain_span (hy : y < 4) (hy' : 2.82 ≤ y) (hq : 9/8*y+y^2/20 ≤ q) :
    4.6 < (4.6-y)*(1.12*exp (3*q/8)) := by
  have ht : 0 < 4.6-y := by linarith only [hy]
  let B := 1-0.572*(4-y)
  have hB : 0 < B := by unfold B;linarith only [hy']
  have h1 : 1.9875-0.572*(4-y) ≤ 3*q/8 := by
    linarith only [hq,sq_nonneg (4-y),hy]
  have h2 : 7.2*B ≤ exp (3*q/8) := by
    have h3 : B ≤ exp (-(0.572*(4-y))) := by
      unfold B
      linarith only [add_one_le_exp (-(0.572*(4-y)))]
    have h4 := mul_le_mul triad11_exp_anchor h3 hB.le (exp_pos _).le
    rw [← exp_add,← sub_eq_add_neg] at h4
    exact h4.trans (exp_le_exp.mpr h1)
  have h3 : 0.575 ≤ (4.6-y)*B := by
    unfold B
    linarith only [hy,hy',mul_nonneg (sub_nonneg.mpr hy') (sub_nonneg.mpr hy.le)]
  linarith only [h3,mul_le_mul_of_nonneg_left h2 ht.le]

theorem triad11_span (hb : 0 < β) (hu : β ≤ 1/4)
    (hx : 0 < x) (hx' : x < 16/9) (hy : 0 < y) (hy' : y < 4) (hv : q < 9)
    (hq : 9/8*y+y^2/20 ≤ q) (h : chordF β q ≤ (1+y/x)^2) :
    x+y < 4.6 := by
  by_contra! hxy
  have h2 : 2.82 ≤ y := by linarith only [hxy,hx']
  have hq' : 3.36 ≤ q := by
    linarith only [hq,h2,pow_le_pow_left₀ (by norm_num) h2 2]
  have h3 := triad11_chord_lower hb hu hq' hv.le hx hy h
  have h4 := triad11_gain_span hy' h2 hq
  have h5 : (4.6-y)*(1+y/x) ≤ 4.6 := by
    rw [mul_add,mul_one,← mul_div_assoc]
    have he : (4.6-y)*y/x ≤ y := by
      rw [div_le_iff₀ hx]
      linarith only [mul_le_mul_of_nonneg_right hxy hy.le]
    linarith only [he]
  exact h4.not_le ((mul_le_mul_of_nonneg_left h3 (show 0 ≤ 4.6-y by linarith only [hy'])).trans h5)

end Selection
