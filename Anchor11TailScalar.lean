import Anchor11Gap
import Cone11Four

/-! Scalar exclusion of the whole tail from 7 onwards. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

open Profiles
variable {p q x y β Λ b A B d : ℝ}

theorem anchor11_long_exp (hq : 7 ≤ q) : 1000 ≤ exp q := by
  apply le_trans _ (exp_le_exp.mpr hq)
  rw [show (7:ℝ) = (↑(7:ℕ):ℝ)*1 by norm_num,exp_nat_mul]
  exact (show (1000:ℝ) ≤ 2.7^7 by norm_num).trans
    (pow_le_pow_left₀ (by norm_num) (by linarith only [exp_one_gt_d9]) _)

theorem anchor11_long_p (hq : 7 ≤ q) (h9 : q ≤ 9) (hu : β ≤ 1/4)
    (hp : 0 < p) (hc : p*(exp q - exp (β*q)) ≤ 2*q+1.1*q^2) : p ≤ 0.11 := by
  have hz : β*q ≤ 9/4 := by
    linarith only [mul_le_mul hu h9 (by linarith only [hq] : 0 ≤ q) (by norm_num)]
  have he := (exp_le_exp.mpr hz).trans anchor11_exp9.le
  have ht := anchor11_long_exp hq
  linarith only [hc,mul_le_mul_of_nonneg_left (sub_le_sub ht he) hp.le,h9,
    pow_le_pow_left₀ (by linarith only [hq] : 0 ≤ q) h9 2]

theorem anchor11_long_pair (hb : 0 < β)
    (hh : exp (β*p)-1 ≤ 1.16*β*x) :
    p ≤ 1.16*x := by
  apply le_of_mul_le_mul_left _ hb
  linarith only [hh,add_one_le_exp (β*p)]

theorem anchor11_long_unit : (2.7862:ℝ) ≤ exp 1.025 := by
  have h := mul_le_mul exp_one_gt_d9.le (add_one_le_exp (0.025:ℝ)) (by norm_num) (exp_pos _).le
  rw [←exp_add,show (1:ℝ)+0.025 = 1.025 by norm_num] at h
  linarith only [h]

theorem anchor11_long_y (hq : 7 ≤ q) (hy : 0 < y) (hu : y ≤ 4) (hc : 3*y ≤ q+4.3) :
    y^2 ≤ 2.1*q := by
  rcases le_total q 7.7 with h|h
  · linarith only [pow_le_pow_left₀ (by positivity) hc 2,
      mul_nonneg (sub_nonneg.mpr hq) (sub_nonneg.mpr h),hq,h]
  linarith only [h,pow_le_pow_left₀ hy.le hu 2]

theorem anchor11_long_secant (hq : 7 ≤ q) (hy : 3*y ≤ q+4.3) (hx : 0 < x)
    (hb : 0 < β) (hl : 0 < Λ) (hp : exp (β*p)-1 ≤ 1.16*β*x)
    (hx' : β*x = Λ*(exp (β*p)-1)) (hy' : β*y = Λ*(1-exp (-(β*q)))) :
    1.025 ≤ β*q := by
  have ht : 1 ≤ 1.16*Λ := by
    apply le_of_mul_le_mul_right _ (mul_pos hb hx)
    linarith only [hx',mul_le_mul_of_nonneg_left hp hl.le]
  let z := β*q
  have hz : 0 < z := mul_pos hb (by linarith only [hq])
  have he : exp (-1.025) ≤ 0.359 := by
    rw [exp_neg,← one_div,div_le_iff₀ (exp_pos _)]
    linarith only [anchor11_long_unit]
  by_contra! hbad
  have hh := convexOn_exp.2 (mem_univ (-1.025:ℝ)) (mem_univ (0:ℝ))
    (show 0 ≤ z*1000/1025 by positivity) (show 0 ≤ 1-z*1000/1025 by unfold z;linarith only [hbad])
    (by ring : z*1000/1025 + (1-z*1000/1025) = 1)
  simp only [smul_eq_mul,mul_zero,add_zero,exp_zero,mul_one,
    show z*1000/1025*(-1.025) = -z by ring] at hh
  have hu : 0.625*z ≤ 1-exp (-z) := by
    linarith only [hh,mul_le_mul_of_nonneg_left he hz.le,hz]
  have hh' := mul_le_mul_of_nonneg_left hu hl.le
  change β*y = Λ*(1-exp (-z)) at hy'
  have hyq : y ≤ 0.5382*q := by linarith only [hy,hq]
  have hyz : β*y ≤ 0.5382*z := by
    unfold z;linarith only [mul_le_mul_of_nonneg_left hyq hb.le]
  linarith only [hy',hh',hyz,hz,mul_le_mul_of_nonneg_right ht hz.le]

theorem anchor11_long_bottom {S V : ℝ}
    (hz : 0 < β*q) (hV : 0 < V) (hS : 0 < S) (hD : 1 < Λ*S)
    (hy' : β*y = Λ*(1-exp (-(β*q)))) (hE : 1.025*(β*y*V) ≤ exp (β*q)-1) :
    0.025 < S*exp (β*q)/V - Λ*S := by
  have ht : Λ*(exp (β*q)-1) = β*y*exp (β*q) := by
    rw [hy',mul_assoc,sub_mul,one_mul,←exp_add,neg_add_cancel,exp_zero]
  have h1 : 1.025*(Λ*V) ≤ exp (β*q) := by
    apply le_of_mul_le_mul_right _ (sub_pos.mpr (one_lt_exp_iff.mpr hz))
    linarith only [congrArg (·*V) ht,mul_le_mul_of_nonneg_right hE (exp_pos (β*q)).le]
  rw [lt_sub_iff_add_lt,lt_div_iff₀ hV]
  linarith only [mul_le_mul_of_nonneg_left h1 hS.le,mul_lt_mul_of_pos_right hD hV]

theorem anchor11_long_credit {S V : ℝ}
    (hq : 7 ≤ q) (hb : 0 < β) (hu : β ≤ 1/4)
    (hz : 1.025 ≤ β*q) (hV : 0 < V) (hS : 0 < S) (hD : 1 < Λ*S)
    (hy' : β*y = Λ*(1-exp (-(β*q)))) (hv : y*V ≤ 1.7*q) :
    8.5 ≤ exp ((1-β)*q)*(S*exp (β*q)/V - Λ*S) := by
  have hq' : 0 < q := by linarith only [hq]
  have hv' := mul_le_mul_of_nonneg_left hv hb.le
  rcases le_total 1.1 (β*q) with hz'|hz'
  · have hE : 1.05*(β*y*V) ≤ exp (β*q)-1 := by
      linarith only [hv',cone11_grow hz',mul_nonneg (sub_nonneg.mpr hz') (mul_pos hb hq').le,
        mul_pos hb hq']
    have hA := cone11_bottom (mul_pos hb hq') hV hS hD hy' hE
    have he : (189:ℝ) ≤ exp ((1-β)*q) := by
      have he' := pow_le_pow_left₀ (by norm_num) anchor11_exp21 2
      rw [sq (exp _),←exp_add] at he'
      refine le_trans (show (189:ℝ) ≤ 13.75^2 by norm_num) (he'.trans (exp_le_exp.mpr ?_))
      linarith only [hq,mul_le_mul_of_nonneg_right hu hq'.le]
    linarith only [mul_le_mul he hA.le (by norm_num) (exp_pos _).le]
  have hE : 1.025*(β*y*V) ≤ exp (β*q)-1 := by
    have hh := mul_le_mul anchor11_long_unit (add_one_le_exp (β*q-1.025))
      (by linarith only [hz]) (exp_pos _).le
    rw [←exp_add,show 1.025+(β*q-1.025)=β*q by ring] at hh
    linarith only [hv',hh,hz]
  have hA := anchor11_long_bottom (mul_pos hb hq') hV hS hD hy' hE
  have he : (340:ℝ) ≤ exp ((1-β)*q) := by
    have hh := mul_le_mul (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2.718)
      (show (2.718:ℝ) ≤ exp 1 by linarith only [exp_one_gt_d9]) 5)
      (quadratic_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 0.9)) (by norm_num) (by positivity)
    rw [←exp_nat_mul,←exp_add,show (↑(5:ℕ):ℝ)*1+0.9=5.9 by norm_num] at hh
    exact le_trans (by linarith only [hh] : (340:ℝ) ≤ exp 5.9)
      (exp_le_exp.mpr (by linarith only [hz',hq]))
  linarith only [mul_le_mul he hA.le (by norm_num) (exp_pos _).le]

theorem anchor11_long_cancel (hy0 : 0 < y) (hy : y ≤ 4) (hx : 0 < x) (hx' : x ≤ 0.1)
    (hb : 0 < β) (hu : β ≤ 1/4)
    (hp : 0 < p) (hd : 0 < d) (hd' : d ≤ 0.30*x) (hpr : p ≤ 1.16*x)
    (hA : 8.5 ≤ exp ((1-β)*q)*A)
    (hB : d/chordR (β*p) ≤ B)
    (hsecond : exp ((1-β)*q)*A + (y/x)^2*exp (-((1-β)*p))*B ≤ (1+y/x)^2*d) : False := by
  have hr : 0 < y/x := div_pos hy0 hx
  have ht := nonreg_left_small hb (by linarith only [hu]) hp hd hB
  have hprod : p*(y/x) ≤ 4.64 := by
    rw [←mul_div_assoc,div_le_iff₀ hx]
    linarith only [mul_le_mul hpr hy hy0.le (by positivity)]
  have hm : exp ((1-β)*q)*A ≤ (1+(y/x)*(2+4.64))*d := by
    linarith only [hsecond,mul_le_mul_of_nonneg_left ht (sq_nonneg (y/x)),
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hprod hr.le) hd.le]
  have hh := hm.trans (mul_le_mul_of_nonneg_left hd' (by positivity))
  have hid : (1+y/x*(2+4.64))*(0.30*x) = 0.30*(x+y*(2+4.64)) := by
    field_simp
    ring
  rw [hid] at hh
  linarith only [hh,hx',hy,hA]

end Selection
