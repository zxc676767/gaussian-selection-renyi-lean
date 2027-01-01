import Triad12Scalar

noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {β x y p q Λ S C : ℝ}

def triad12J (q : ℝ) := 1+0.0675*q+0.135^2*q^2/12

theorem triad12_secant_right (hb : 0 < β) (hu : β ≤ 0.135) (hq : 0 < q)
    (hΛ : 0 < Λ) (hy : β*y = Λ*(1-exp (-(β*q)))) :
    Λ*q ≤ triad12J q*y := by
  have hz := mul_pos hb hq
  have hh : β*q ≤ 0.135*q := by linarith only [mul_le_mul_of_nonneg_right hu hq.le]
  have he : 1+β*q/2+(β*q)^2/12 ≤ triad12J q := by
    unfold triad12J
    linarith only [hh,pow_le_pow_left₀ hz.le hh 2]
  have h := (triad12_bernoulli hz.le).trans
    (mul_le_mul_of_nonneg_right he (sub_nonneg.mpr (one_le_exp hz.le)))
  have ht : β*q ≤ triad12J q*(1-exp (-(β*q))) := by
    rw [exp_neg,← one_div,show (1:ℝ)-1/exp (β*q) = (exp (β*q)-1)/exp (β*q) by
      rw [sub_div,div_self (exp_pos (β*q)).ne'],← mul_div_assoc,le_div_iff₀ (exp_pos _)]
    exact h
  apply le_of_mul_le_mul_left _ hb
  linarith only [mul_le_mul_of_nonneg_left ht hΛ.le,congrArg (fun t => triad12J q*t) hy]

theorem triad12_secant_left (hb : 0 < β) (hu : β ≤ 0.135) (hp : 0 < p)
    (hp' : p < 2) (hΛ : 0 < Λ) (hl : β*x = Λ*(exp (β*p)-1))
     : (1-0.0675*p)*x ≤ Λ*p := by
  have hz := mul_pos hb hp
  have h : β*p ≤ 0.135*p := by linarith only [mul_le_mul_of_nonneg_right hu hp.le]
  have he := inter11_exp_upper hz.le (by linarith only [h,hp'])
  rw [le_div_iff₀ (by linarith only [h,hp'])] at he
  have ht : (exp (β*p)-1)*(1-0.0675*p) ≤ β*p := by
    linarith only [he,mul_le_mul_of_nonneg_left h (sub_nonneg.mpr (one_le_exp hz.le))]
  apply le_of_mul_le_mul_left _ hb
  linarith only [mul_le_mul_of_nonneg_left ht hΛ.le,congrArg (fun t => t*(1-0.0675*p)) hl]

def triad12Z (C q : ℝ) := 0.27*q/(C*triad12J q)

theorem triad12_j_pos (hq : 0 ≤ q) : 0 < triad12J q := by
  unfold triad12J
  positivity

theorem triad12_shift (hq : 0 < q) (hΛ : 0 < Λ) (hC : 0 < C) (hx : 0 < x)
    (hl : (1-0.0675*p)*x ≤ Λ*p) (hr : Λ*q ≤ triad12J q*y) (hP : p ≤ C*x) :
    (1-0.0675*p)*triad12Z C q ≤ 0.27*y := by
  have hh : 1-0.0675*p ≤ Λ*C := by
    apply le_of_mul_le_mul_right _ hx
    linarith only [hl,mul_le_mul_of_nonneg_left hP hΛ.le]
  rw [triad12Z,← mul_div_assoc,div_le_iff₀ (mul_pos hC (triad12_j_pos hq.le))]
  linarith only [mul_le_mul_of_nonneg_right hh hq.le,mul_le_mul_of_nonneg_left hr hC.le]

theorem triad12_boost (hy : 0 < y) (hq : 0 < q) (h6 : q ≤ 6)
    (hS : 0 < S) (hs : 1+0.007*p < Λ*S) (hr : Λ*q ≤ triad12J q*y)
    (hc : (exp (0.27*y)-1)*S*0.04 ≤ 0.27*(exp (0.04*q)-1))
    (hp : 0 < p)
    (hf : triad12J q ≤ (1+0.007*p)*triad12G (0.27*y)*(1-0.02*q)) : False := by
  have hn : 0 ≤ 1-0.02*q := by linarith only [h6]
  have he := mul_le_mul_of_nonneg_right (triad12_g_lower (show 0 ≤ 0.27*y by positivity)) hn
  have hg : 0.27*y*triad12J q ≤ (1+0.007*p)*(exp (0.27*y)-1)*(1-0.02*q) := by
    linarith only [mul_le_mul_of_nonneg_left he (show 0 ≤ 1+0.007*p by positivity),
      mul_le_mul_of_nonneg_left hf (show 0 ≤ 0.27*y by positivity)]
  have hv := inter11_exp_upper (show 0 ≤ 0.04*q by positivity) (by linarith only [h6])
  rw [le_div_iff₀ (by linarith only [h6])] at hv
  have hk : (1+0.007*p)*q < S*triad12J q*y := by
    linarith only [mul_lt_mul_of_pos_right hs hq,mul_le_mul_of_nonneg_left hr hS.le]
  have hc' : (exp (0.27*y)-1)*S*(1-0.02*q) ≤ 0.27*q := by
    linarith only [hv,mul_le_mul_of_nonneg_right hc hn]
  linarith only [hk,mul_le_mul_of_nonneg_left hg hS.le,
    mul_le_mul_of_nonneg_left hc' (show 0 ≤ 1+0.007*p by positivity)]

end Selection
