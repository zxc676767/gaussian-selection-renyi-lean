import Inter11Cosh

noncomputable section
open Real Set Profiles
namespace Selection

variable {p q x y b β Λ : ℝ}

theorem inter11_q45 (hq : 4.5 ≤ q) : exp (-q) ≤ 0.012 := by
  rw [exp_neg,←one_div,div_le_iff₀ (exp_pos _)]
  have h1 : (89:ℝ) ≤ exp 4.5 := by
    have ht := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2.718)
      (show (2.718:ℝ) ≤ exp 1 by linarith only [exp_one_gt_d9]) 9
    rw [←exp_nat_mul] at ht
    apply le_of_pow_le_pow_left₀ (by decide : (2:ℕ) ≠ 0) (by positivity)
    rw [←exp_nat_mul]
    norm_num at ht ⊢
    linarith only [ht]
  linarith only [h1.trans (exp_le_exp.mpr hq)]

theorem inter11_cosh45_ratio (hp : 0 < p) (hu : p ≤ 0.85) :
    p*(exp p+1.012) ≤ (2.012+p^2/6)*(exp p-1) := by
  have hh : 2+p^2/6+p ≤ (2+p^2/6-p)*(SharpGap.num p/SharpGap.den p) := by
    rw [←mul_div_assoc,le_div_iff₀ (SharpGap.den_pos _)]
    unfold SharpGap.num SharpGap.den
    linarith only [pow_nonneg hp.le 5]
  have ht := hh.trans (mul_le_mul_of_nonneg_left (SharpGap.pade_exp p)
    (show 0 ≤ 2+p^2/6-p by linarith only [hu,sq_nonneg p]))
  linarith only [ht,add_one_le_exp p]

theorem inter11_cosh45_pair (hp : 0 < p) (hq : 4.5 ≤ q) (hx : 0 < x) (h69 : x ≤ 0.69)
    (hb : 0 < β) (hb' : β ≤ 0.1) (h0 : 0 < b)
    (hn : b*exp p+b+b*exp (-q) = 1)
    (hh : b*exp p-b ≤ 0.566*x) :
    0.302 ≤ b ∧ exp (β*p)-1 ≤ (1.145+0.18*x)*β*x := by
  have h1 := mul_le_mul_of_nonneg_left (inter11_q45 hq) h0.le
  have hl : 0.302 ≤ b := by linarith only [hh,hn,h1,h69]
  have he' : exp p ≤ 2.3 := by
    apply le_of_mul_le_mul_left _ h0
    linarith only [hh,h69,hl]
  have hu : p ≤ 0.85 := by
    have ht := SharpGap.pade_exp 0.85
    apply exp_le_exp.mp
    exact he'.trans ((show (2.3:ℝ) ≤ SharpGap.num 0.85/SharpGap.den 0.85 by
      norm_num [SharpGap.num, SharpGap.den]).trans ht)
  have hp' : p ≤ (2.012+p^2/6)*(0.566*x) := by
    have ha := mul_le_mul_of_nonneg_left (inter11_cosh45_ratio hp hu) h0.le
    have ht : 1 ≤ b*(exp p+1.012) := by linarith only [hn,h1]
    linarith only [ha,mul_le_mul_of_nonneg_left ht hp.le,
      mul_le_mul_of_nonneg_left hh (show 0 ≤ 2.012+p^2/6 by positivity)]
  have hpx : p ≤ 1.21*x := by
    linarith only [hp',hx,mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hp.le hu 2) hx.le]
  have hz : β*p ≤ 0.085 := by linarith only [mul_le_mul hb' hu hp.le (by norm_num)]
  have ht := inter11_exp_upper (mul_pos hb hp).le (by linarith only [hz])
  have hd : (2.012+p^2/6)*0.566 ≤ (1.145+0.18*x)*(1-β*p/2) := by
    have hbp := mul_le_mul_of_nonneg_right hb' hp.le
    linarith only [hx,hpx,hbp,mul_le_mul_of_nonneg_right hbp hx.le,
      mul_le_mul_of_nonneg_right hu hp.le,mul_le_mul_of_nonneg_right hu hx.le]
  refine ⟨hl,ht.trans ?_⟩
  rw [div_le_iff₀ (by linarith only [hz])]
  linarith only [mul_le_mul_of_nonneg_left hp' hb.le,
    mul_le_mul_of_nonneg_right hd (mul_pos hb hx).le]



theorem inter11_fixed_offset (hx : 0 < x) (hq : 4.5 ≤ q) (hu : q ≤ 5)
    (hyq : y^2 ≤ 4*q) (he : exp (3*q/4) ≤ 1+y/x*(2+q)) (h0 : 0 < b)
    (hn : b*exp p+b+b*exp (-q) = 1)
    (hd : b*exp p-b ≤ 0.566*x)
    (hcone : b*exp (-q) ≤ 0.28^2*exp (3*1.25^2-2*1.25*(y+x/2))) :
    x ≤ 0.69 := by
  have he' : (29:ℝ) ≤ exp 3.375 := by
    have ht := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2.718)
      (show (2.718:ℝ) ≤ exp 1 by linarith only [exp_one_gt_d9]) 27
    rw [←exp_nat_mul] at ht
    apply le_of_pow_le_pow_left₀ (by decide : (8:ℕ) ≠ 0) (by positivity)
    rw [←exp_nat_mul]
    norm_num at ht ⊢
    linarith only [ht]
  have hh : 29*(3*q/4-3.375+1) ≤ 1+y/x*(2+q) := by
    refine le_trans ?_ he
    have ht := mul_le_mul he' (add_one_le_exp (3*q/4-3.375))
      (by linarith only [hq]) (exp_pos _).le
    rwa [←exp_add,show 3.375+(3*q/4-3.375) = 3*q/4 by ring] at ht
  let W := 29*(3*q/4-3.375+1)-1
  have hw : 0 < W := by unfold W;linarith only [hq]
  rw [div_mul_eq_mul_div] at hh
  have hh' := (le_div_iff₀ hx).mp (show W ≤ y*(2+q)/x by unfold W;linarith only [hh])
  have hf := mul_nonneg (sub_nonneg.mpr hq) (sub_nonneg.mpr hu)
  have h2 : 0 ≤ 2+q := by linarith only [hq]
  have hpre : x ≤ 1 := by
    have hy' : y ≤ 0.5*q+2 := by linarith only [hyq,sq_nonneg (y-4)]
    have hh'' := hh'.trans (mul_le_mul_of_nonneg_right hy' h2)
    apply le_of_mul_le_mul_left _ hw
    unfold W at hh'' ⊢
    linarith only [hh'',hf,hq,hu]
  have hl : 0.215 ≤ b := by
    linarith only [hd,hn,hpre,mul_le_mul_of_nonneg_left (inter11_q45 hq) h0.le]
  have hy' : 2.5*y+1.25*x ≤ q+3.6875 := by
    have hh' : 0.28^2*exp 1 ≤ b := by linarith only [hl,exp_one_lt_d9]
    have ha := (mul_le_mul_of_nonneg_right hh' (exp_pos (-q)).le).trans hcone
    rw [mul_assoc,← exp_add] at ha
    have hv := exp_le_exp.mp (le_of_mul_le_mul_left ha (by norm_num))
    linarith only [hv]
  apply le_of_mul_le_mul_left _ (show 0 < 2.5*W+1.25*(2+q) by positivity)
  unfold W at hh' ⊢
  linarith only [hh',hf,hq,hu,mul_le_mul_of_nonneg_right hy' h2]

theorem inter11_fixed_lower (h4 : 4.5 ≤ q) (h5 : q ≤ 5) :
    (1.145*(q+3.35)+0.125*(q-4.5))/2.5 < 10*(1-exp (-(0.1*q))) := by
  have he4 : exp (-0.45) ≤ 0.638 := by
    rw [exp_neg,← one_div,div_le_iff₀ (exp_pos _)]
    have h := SharpGap.pade_exp 0.45
    have hh : (1.568:ℝ) ≤ SharpGap.num 0.45/SharpGap.den 0.45 := by
      norm_num [SharpGap.num, SharpGap.den]
    linarith only [h,hh]
  have he5 : exp (-0.5) ≤ 0.607 := by
    rw [exp_neg,← one_div,div_le_iff₀ (exp_pos _)]
    have h := SharpGap.pade_exp 0.5
    have hh : (1.648:ℝ) ≤ SharpGap.num 0.5/SharpGap.den 0.5 := by
      norm_num [SharpGap.num, SharpGap.den]
    linarith only [h,hh]
  have ht := convexOn_exp.2 (mem_univ (-0.45:ℝ)) (mem_univ (-0.5:ℝ))
    (show 0 ≤ 2*(5-q) by linarith only [h5]) (show 0 ≤ 2*(q-4.5) by linarith only [h4])
    (by ring : 2*(5-q) + 2*(q-4.5) = 1)
  simp only [smul_eq_mul,show 2*(5-q)*(-0.45)+2*(q-4.5)*(-0.5) = -(0.1*q) by ring] at ht
  rw [div_lt_iff₀ (by norm_num)]
  linarith only [h4,h5,ht,mul_le_mul_of_nonneg_left he4 (sub_nonneg.mpr h5),
    mul_le_mul_of_nonneg_left he5 (sub_nonneg.mpr h4)]

end Selection
