import Anchor11Final

noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {β x y p q Λ S C : ℝ}

/-- The lower Padé certificate implies the Bernoulli upper bound. -/
theorem triad12_bernoulli (hp : 0 ≤ p) :
    p*exp p ≤ (1+p/2+p^2/12)*(exp p-1) := by
  have hd : 0 ≤ 1-p/2+p^2/12 := by linarith only [sq_nonneg (p-3)]
  have h : 1+p/2+p^2/12 ≤ (1-p/2+p^2/12)*(SharpGap.num p/SharpGap.den p) := by
    rw [← mul_div_assoc,le_div_iff₀ (SharpGap.den_pos _)]
    unfold SharpGap.num SharpGap.den
    linarith only [pow_nonneg hp 5]
  linarith only [h.trans (mul_le_mul_of_nonneg_left (SharpGap.pade_exp p) hd)]

theorem triad12_high (hp : 0 < p) (hp' : p < 0.6) (hq : 4 ≤ q) (hx : 0 < x)
    {b : ℝ} (hb : 0 < b) (hn : b*exp p+b+b*exp (-q) = 1)
    (hh : b*exp p-b ≤ 0.566*x) : p ≤ 1.18*x := by
  have h1 : exp (-q) ≤ 0.02 := by
    rw [exp_neg,← one_div,div_le_iff₀ (exp_pos _)]
    linarith only [anchor11_exp_four.trans (exp_le_exp.mpr hq)]
  have h2 : p^2 ≤ 0.36 := by
    exact (pow_le_pow_left₀ hp.le hp'.le 2).trans (by norm_num)
  have he : 0 ≤ exp p - 1 := sub_nonneg.mpr (one_le_exp hp.le)
  have h : p*(exp p+1+exp (-q)) ≤ 2.08*(exp p-1) := by
    linarith only [triad12_bernoulli hp.le,mul_le_mul_of_nonneg_right h2 he,
      add_one_le_exp p,mul_le_mul_of_nonneg_left h1 hp.le]
  have ht := mul_le_mul_of_nonneg_left h hb.le
  linarith only [hx,ht,hh,congrArg (fun t => p*t) hn]

def triad12D (q : ℝ) := 1+q/16+q^2/768

theorem triad12_slope_right (hb : 0 < β) (hu : β ≤ 1/8) (hq : 0 < q)
    (hΛ : 0 < Λ) (hy : β*y = Λ*(1-exp (-(β*q)))) :
    Λ*q ≤ triad12D q*y := by
  have hz := mul_pos hb hq
  have hh : β*q ≤ q/8 := by linarith only [mul_le_mul_of_nonneg_right hu hq.le]
  have he : 1+β*q/2+(β*q)^2/12 ≤ triad12D q := by
    unfold triad12D
    linarith only [hh,pow_le_pow_left₀ hz.le hh 2]
  have h := (triad12_bernoulli hz.le).trans
    (mul_le_mul_of_nonneg_right he (sub_nonneg.mpr (one_le_exp hz.le)))
  have ht : β*q ≤ triad12D q*(1-exp (-(β*q))) := by
    rw [exp_neg,← one_div,show (1:ℝ)-1/exp (β*q) = (exp (β*q)-1)/exp (β*q) by
      rw [sub_div,div_self (exp_pos (β*q)).ne'],← mul_div_assoc,le_div_iff₀ (exp_pos _)]
    exact h
  apply le_of_mul_le_mul_left _ hb
  linarith only [mul_le_mul_of_nonneg_left ht hΛ.le,congrArg (fun t => triad12D q*t) hy]

theorem triad12_slope_left (hb : 0 < β) (hu : β ≤ 1/8) (hp : 0 < p)
    (hp' : p < 2) (hx : 0 < x) (hΛ : 0 < Λ) (hl : β*x = Λ*(exp (β*p)-1))
    (hP : p ≤ C*x) : 1-p/16 ≤ Λ*C := by
  have hz := mul_pos hb hp
  have h : β*p ≤ p/8 := by linarith only [mul_le_mul_of_nonneg_right hu hp.le]
  have he := inter11_exp_upper hz.le (by linarith only [h,hp'])
  rw [le_div_iff₀ (by linarith only [h,hp'])] at he
  have ht : (exp (β*p)-1)*(1-p/16) ≤ β*(C*x) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hP hb.le)
    linarith only [he,mul_le_mul_of_nonneg_left h (sub_nonneg.mpr (one_le_exp hz.le))]
  apply le_of_mul_le_mul_right _ (mul_pos hb hx)
  linarith only [mul_le_mul_of_nonneg_left ht hΛ.le,congrArg (fun t => t*(1-p/16)) hl]

end Selection
