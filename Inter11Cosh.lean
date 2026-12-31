import Inter11Ratio

noncomputable section
open Real Set Profiles
namespace Selection

variable {p q x y b β Λ : ℝ}

theorem inter11_q5 (hq : 5 ≤ q) : exp (-q) ≤ 0.01 := by
  rw [exp_neg,←one_div,div_le_iff₀ (exp_pos _)]
  have h1 : (100:ℝ) ≤ exp 5 := by
    rw [show (5:ℝ) = ↑(5:ℕ)*1 by norm_num,exp_nat_mul]
    exact (show (100:ℝ) ≤ 2.7^5 by norm_num).trans
      (pow_le_pow_left₀ (by norm_num) (by linarith only [exp_one_gt_d9]) _)
  linarith only [h1.trans (exp_le_exp.mpr hq)]

theorem inter11_cosh_ratio (hp : 0 < p) (hu : p ≤ 0.72) :
    p*(exp p+1.01) ≤ (2.01+p^2/6)*(exp p-1) := by
  have hh : 2+p^2/6+p ≤ (2+p^2/6-p)*(SharpGap.num p/SharpGap.den p) := by
    rw [←mul_div_assoc,le_div_iff₀ (SharpGap.den_pos _)]
    unfold SharpGap.num SharpGap.den
    linarith only [pow_nonneg hp.le 5]
  have ht := hh.trans (mul_le_mul_of_nonneg_left (SharpGap.pade_exp p)
    (show 0 ≤ 2+p^2/6-p by linarith only [hu,sq_nonneg p]))
  linarith only [ht,add_one_le_exp p]

theorem inter11_cosh_pair (hp : 0 < p) (hq : 5 ≤ q) (hx : 0 < x) (h60 : x ≤ 0.6)
    (hb : 0 < β) (hb' : β ≤ 0.1) (h0 : 0 < b)
    (hn : b*exp p+b+b*exp (-q) = 1)
    (hh : b*exp p-b ≤ 0.566*x) :
    0.328 ≤ b ∧ exp (β*p)-1 ≤ (1.145+0.16*x)*β*x := by
  have h1 := mul_le_mul_of_nonneg_left (inter11_q5 hq) h0.le
  have hl : 0.328 ≤ b := by linarith only [hh,hn,h1,h60]
  have he' : exp p ≤ 2.04 := by
    apply le_of_mul_le_mul_left _ h0
    linarith only [hh,h60,hl]
  have hu : p ≤ 0.72 := by
    have ht := SharpGap.pade_exp 0.72
    apply exp_le_exp.mp
    exact he'.trans ((show (2.04:ℝ) ≤ SharpGap.num 0.72/SharpGap.den 0.72 by
      norm_num [SharpGap.num, SharpGap.den]).trans ht)
  have hp' : p ≤ (2.01+p^2/6)*(0.566*x) := by
    have ha := mul_le_mul_of_nonneg_left (inter11_cosh_ratio hp hu) h0.le
    have ht : 1 ≤ b*(exp p+1.01) := by linarith only [hn,h1]
    linarith only [ha,mul_le_mul_of_nonneg_left ht hp.le,
      mul_le_mul_of_nonneg_left hh (show 0 ≤ 2.01+p^2/6 by positivity)]
  have hpx : p ≤ 1.19*x := by
    linarith only [hp',hx,mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hp.le hu 2) hx.le]
  have hz : β*p ≤ 0.072 := by linarith only [mul_le_mul hb' hu hp.le (by norm_num)]
  have ht := inter11_exp_upper (mul_pos hb hp).le (by linarith only [hz])
  have hd : (2.01+p^2/6)*0.566 ≤ (1.145+0.16*x)*(1-β*p/2) := by
    have hbp := mul_le_mul_of_nonneg_right hb' hp.le
    linarith only [hx,hpx,hbp,mul_le_mul_of_nonneg_right hbp hx.le,
      mul_le_mul_of_nonneg_right hu hp.le,mul_le_mul_of_nonneg_right hu hx.le]
  refine ⟨hl,ht.trans ?_⟩
  rw [div_le_iff₀ (by linarith only [hz])]
  linarith only [mul_le_mul_of_nonneg_left hp' hb.le,
    mul_le_mul_of_nonneg_right hd (mul_pos hb hx).le]

end Selection
