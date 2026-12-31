import Anchor11TailScalar

/-! Quarter-interval secant comparison for 13/2 ≤ q ≤ 7. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

open Profiles
variable {p q x y β Λ z m S V : ℝ}

theorem anchor11_half_p (hq : 6.5 ≤ q) (h7 : q ≤ 7) (hu : β ≤ 1/4)
    (hp : 0 < p) (hc : p*(exp q - exp (β*q)) ≤ 2*q+1.1*q^2) : p ≤ 0.11 := by
  have hz : β*q ≤ 9/4 := by
    linarith only [mul_le_mul hu h7 (by linarith only [hq] : 0 ≤ q) (by norm_num)]
  have he := (exp_le_exp.mpr hz).trans anchor11_exp9.le
  have ht : 650 ≤ exp q := by
    apply le_trans _ (exp_le_exp.mpr hq)
    have h := mul_le_mul (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2.718)
      (show (2.718:ℝ) ≤ exp 1 by linarith only [exp_one_gt_d9]) 6)
      (quadratic_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 0.5)) (by norm_num) (by positivity)
    rw [←exp_nat_mul,←exp_add,show (↑(6:ℕ):ℝ)*1+0.5=6.5 by norm_num] at h
    linarith only [h]
  linarith only [hc,mul_le_mul_of_nonneg_left (sub_le_sub ht he) hp.le,h7,
    pow_le_pow_left₀ (by linarith only [hq] : 0 ≤ q) h7 2]

theorem anchor11_half_exp : (2.611:ℝ) ≤ exp 0.96 := by
  have ht := inter11_exp_upper (by norm_num : (0:ℝ) ≤ 0.04) (by norm_num)
  rw [show (0.96:ℝ) = 1-0.04 by norm_num,exp_sub,le_div_iff₀ (exp_pos _)]
  linarith only [ht,exp_one_gt_d9]

theorem anchor11_half_secant (hq : 6.5 ≤ q) (hy : 3*y ≤ q+4.3) (hx : 0 < x)
    (hb : 0 < β) (hl : 0 < Λ) (hp : exp (β*p)-1 ≤ 1.16*β*x)
    (hx' : β*x = Λ*(exp (β*p)-1)) (hy' : β*y = Λ*(1-exp (-(β*q)))) :
    0.96 ≤ β*q := by
  have ht : 1 ≤ 1.16*Λ := by
    apply le_of_mul_le_mul_right _ (mul_pos hb hx)
    linarith only [hx',mul_le_mul_of_nonneg_left hp hl.le]
  let z := β*q
  have hz : 0 < z := mul_pos hb (by linarith only [hq])
  have he : exp (-0.96) ≤ 0.383 := by
    rw [exp_neg,← one_div,div_le_iff₀ (exp_pos _)]
    linarith only [anchor11_half_exp]
  by_contra! hbad
  have hh := convexOn_exp.2 (mem_univ (-0.96:ℝ)) (mem_univ (0:ℝ))
    (show 0 ≤ z*100/96 by positivity) (show 0 ≤ 1-z*100/96 by unfold z;linarith only [hbad])
    (by ring : z*100/96 + (1-z*100/96) = 1)
  simp only [smul_eq_mul,mul_zero,add_zero,exp_zero,mul_one,
    show z*100/96*(-0.96) = -z by ring] at hh
  have hu : 0.6427*z ≤ 1-exp (-z) := by
    linarith only [hh,mul_le_mul_of_nonneg_left he hz.le,hz]
  have hh' := mul_le_mul_of_nonneg_left hu hl.le
  change β*y = Λ*(1-exp (-z)) at hy'
  have hyq : y ≤ 0.554*q := by linarith only [hy,hq]
  have hyz : β*y ≤ 0.554*z := by
    unfold z;linarith only [mul_le_mul_of_nonneg_left hyq hb.le]
  linarith only [hy',hh',hyz,hz,mul_le_mul_of_nonneg_right ht hz.le]

theorem anchor11_half_cost (hz : 0 < β*q) (hV : 0 < V) (hS : 0 < S) (hD : 1 < Λ*S)
    (hy' : β*y = Λ*(1-exp (-(β*q)))) (hm : 0 < m)
    (hE : (1+m)*(β*y*V) ≤ exp (β*q)-1) :
    m < S*exp (β*q)/V - Λ*S := by
  have ht : Λ*(exp (β*q)-1) = β*y*exp (β*q) := by
    rw [hy',mul_assoc,sub_mul,one_mul,←exp_add,neg_add_cancel,exp_zero]
  have h1 : (1+m)*(Λ*V) ≤ exp (β*q) := by
    apply le_of_mul_le_mul_right _ (sub_pos.mpr (one_lt_exp_iff.mpr hz))
    linarith only [congrArg (fun t => (1+m)*t*V) ht,mul_le_mul_of_nonneg_right hE (exp_pos (β*q)).le]
  rw [lt_sub_iff_add_lt,lt_div_iff₀ hV]
  have hh := mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_right hD hV) hm
  linarith only [mul_le_mul_of_nonneg_left h1 hS.le,hh,
    mul_lt_mul_of_pos_right hD hV]

theorem anchor11_half_shift (hq : 6.5 ≤ q) (h7 : q ≤ 7) (hy : 0 < y) (hyq : 3*y ≤ q+4.3)
    (hb : 0 < β) (hD : 1 < Λ*S) (hy' : β*y = Λ*(1-exp (-(β*q))))
    (ht : 3*y/4*V ≤ q-y/4*S+(3*y/4)^2/3) :
    β*y*V ≤ (4/3+2.03/4)*(β*q) - (1-exp (-(β*q)))/3 := by
  have hh : y^2 ≤ 2.03*q := by
    linarith only [pow_le_pow_left₀ (by positivity) hyq 2,
      mul_nonneg (sub_nonneg.mpr hq) (sub_nonneg.mpr h7),hq,h7]
  have he : 1-exp (-(β*q)) ≤ β*y*S := by
    have hz := mul_pos hb (by linarith only [hq] : 0 < q)
    have hr := sub_nonneg.mpr (exp_le_one_iff.mpr (neg_nonpos.mpr hz.le))
    linarith only [mul_le_mul_of_nonneg_right hD.le hr,congrArg (fun t => t*S) hy']
  linarith only [mul_le_mul_of_nonneg_left ht hb.le,mul_le_mul_of_nonneg_left hh hb.le,he]

theorem anchor11_half_credit (hq : 6.5 ≤ q) (hb : 0 < β) (hu : β ≤ 1/4)
    (hz : 0.96 ≤ β*q) (hV : 0 < V) (hS : 0 < S) (hD : 1 < Λ*S)
    (hy' : β*y = Λ*(1-exp (-(β*q))))
    (hv : β*y*V ≤ (4/3+2.03/4)*(β*q) - (1-exp (-(β*q)))/3) :
    7.25 ≤ exp ((1-β)*q)*(S*exp (β*q)/V - Λ*S) := by
  have hq' : 0 < q := by linarith only [hq]
  rcases le_total 1.02 (β*q) with hz'|hz'
  · have h0 : (2.772:ℝ) ≤ exp 1.02 := by
      have h := mul_le_mul exp_one_gt_d9.le (add_one_le_exp (0.02:ℝ)) (by norm_num) (exp_pos _).le
      rw [←exp_add,show (1:ℝ)+0.02=1.02 by norm_num] at h
      linarith only [h]
    have h1 : exp (-(β*q)) ≤ 0.361 := by
      rw [exp_neg,←one_div,div_le_iff₀ (exp_pos _)]
      linarith only [h0.trans (exp_le_exp.mpr hz')]
    have hE : (1+0.06)*(β*y*V) ≤ exp (β*q)-1 := by
      have h := mul_le_mul h0 (add_one_le_exp (β*q-1.02)) (by linarith only [hz']) (exp_pos _).le
      rw [←exp_add,show 1.02+(β*q-1.02)=β*q by ring] at h
      linarith only [h,h1,hv,hz']
    have hA := anchor11_half_cost (mul_pos hb hq') hV hS hD hy' (by norm_num) hE
    have he : (125:ℝ) ≤ exp ((1-β)*q) := by
      have h := inter11_exp_upper (by norm_num : (0:ℝ) ≤ 0.125) (by norm_num)
      have hh := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2.718)
        (show (2.718:ℝ) ≤ exp 1 by linarith only [exp_one_gt_d9]) 5
      refine le_trans ?_ (exp_le_exp.mpr (show 5-0.125 ≤ (1-β)*q by
        linarith only [hq,mul_le_mul_of_nonneg_right hu hq'.le]))
      rw [exp_sub,le_div_iff₀ (exp_pos _),show (5:ℝ) = (↑(5:ℕ):ℝ)*1 by norm_num,exp_nat_mul]
      linarith only [h,hh]
    linarith only [mul_le_mul he hA.le (by norm_num) (exp_pos _).le]
  have h1 : exp (-(β*q)) ≤ 0.383 := by
    rw [exp_neg,←one_div,div_le_iff₀ (exp_pos _)]
    linarith only [anchor11_half_exp.trans (exp_le_exp.mpr hz)]
  have hE : (1+0.031)*(β*y*V) ≤ exp (β*q)-1 := by
    have h := mul_le_mul anchor11_half_exp (add_one_le_exp (β*q-0.96))
      (by linarith only [hz]) (exp_pos _).le
    rw [←exp_add,show 0.96+(β*q-0.96)=β*q by ring] at h
    linarith only [h,h1,hv,hz]
  have hA := anchor11_half_cost (mul_pos hb hq') hV hS hD hy' (by norm_num) hE
  have he : (236:ℝ) ≤ exp ((1-β)*q) := by
    have hh := mul_le_mul (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2.718)
      (show (2.718:ℝ) ≤ exp 1 by linarith only [exp_one_gt_d9]) 5)
      (quadratic_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 0.48)) (by norm_num) (by positivity)
    rw [←exp_nat_mul,←exp_add,show (↑(5:ℕ):ℝ)*1+0.48=5.48 by norm_num] at hh
    exact le_trans (by linarith only [hh] : (236:ℝ) ≤ exp 5.48)
      (exp_le_exp.mpr (by linarith only [hz',hq]))
  linarith only [mul_le_mul he hA.le (by norm_num) (exp_pos _).le]

end Selection
