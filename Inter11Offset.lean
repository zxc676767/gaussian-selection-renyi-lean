import Inter11Cosh

noncomputable section
open Real Set Profiles
namespace Selection

variable {p q x y b β Λ : ℝ}

theorem inter11_balanced_offset (hx : 0 < x) (h78 : x ≤ 0.78) (hq : 5 ≤ q) (hu : q ≤ 6)
    (he : exp (3*q/4) ≤ 1+y/x*(2+q)) (h0 : 0 < b)
    (hn : b*exp p+b+b*exp (-q) = 1)
    (hd : b*exp p-b ≤ 0.566*x)
    (hcone : b*exp (-q) ≤ (0.4/1.5)^2*exp (3*1.5^2-2*1.5*(y+x/2))) :
    x ≤ 0.60 := by
  have hl : 0.277 ≤ b := by
    linarith only [hd,hn,h78,mul_le_mul_of_nonneg_left (inter11_q5 hq) h0.le]
  have hy' : y ≤ (q+5.45)/3 := by
    have ht := inter11_exp_upper (by norm_num : (0:ℝ) ≤ 0.3) (by norm_num)
    have hh' : (0.4/1.5)^2*exp 1.3 ≤ b := by
      rw [show (1.3:ℝ)=1+0.3 by norm_num,exp_add]
      have h1 : exp 0.3 ≤ 1.36 := by linarith only [ht]
      linarith only [hl,mul_le_mul exp_one_lt_d9.le h1 (exp_pos _).le (by norm_num)]
    have ha := (mul_le_mul_of_nonneg_right hh' (exp_pos (-q)).le).trans hcone
    rw [mul_assoc,← exp_add] at ha
    have hv := exp_le_exp.mp (le_of_mul_le_mul_left ha (by norm_num))
    linarith only [hv,hx]
  have he' : (42:ℝ) ≤ exp 3.75 := by
    have ht := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2.718)
      (show (2.718:ℝ) ≤ exp 1 by linarith only [exp_one_gt_d9]) 15
    rw [←exp_nat_mul] at ht
    apply le_of_pow_le_pow_left₀ (by decide : (4:ℕ) ≠ 0) (by positivity)
    rw [←exp_nat_mul]
    norm_num at ht ⊢
    linarith only [ht]
  have hh : 42*(3*q/4-3.75+1) ≤ 1+y/x*(2+q) := by
    refine le_trans ?_ he
    have ht := mul_le_mul he' (add_one_le_exp (3*q/4-3.75))
      (by linarith only [hq]) (exp_pos _).le
    rwa [←exp_add,show 3.75+(3*q/4-3.75) = 3*q/4 by ring] at ht
  let W := 42*(3*q/4-3.75+1)-1
  have hw : 0 < W := by unfold W;linarith only [hq]
  rw [div_mul_eq_mul_div] at hh
  have hh' := (le_div_iff₀ hx).mp (show W ≤ y*(2+q)/x by unfold W;linarith only [hh])
  have hh'' := hh'.trans (mul_le_mul_of_nonneg_right hy' (show 0 ≤ 2+q by linarith only [hq]))
  have hf := mul_nonneg (sub_nonneg.mpr hq) (sub_nonneg.mpr hu)
  apply le_of_mul_le_mul_left _ hw
  unfold W at hh'' ⊢
  linarith only [hh'',hf,hq,hu]

theorem inter11_balanced_lower (h5 : 5 ≤ q) (h6 : q ≤ 6) :
    (1.145*(q+5.25)+0.1*(q-5))/3 < 10*(1-exp (-(0.1*q))) := by
  have he5 : exp (-0.5) ≤ 0.607 := by
    rw [exp_neg,← one_div,div_le_iff₀ (exp_pos _)]
    have h := SharpGap.pade_exp 0.5
    have hh : (1.648:ℝ) ≤ SharpGap.num 0.5/SharpGap.den 0.5 := by
      norm_num [SharpGap.num, SharpGap.den]
    linarith only [h,hh]
  have he6 : exp (-0.6) ≤ 0.551 := by
    rw [exp_neg,← one_div,div_le_iff₀ (exp_pos _)]
    have h := SharpGap.pade_exp 0.6
    have hh : (1.82:ℝ) ≤ SharpGap.num 0.6/SharpGap.den 0.6 := by
      norm_num [SharpGap.num, SharpGap.den]
    linarith only [h,hh]
  have ht := convexOn_exp.2 (mem_univ (-0.5:ℝ)) (mem_univ (-0.6:ℝ))
    (show 0 ≤ 6-q by linarith only [h6]) (show 0 ≤ q-5 by linarith only [h5])
    (by ring : 6-q + (q-5) = 1)
  simp only [smul_eq_mul,show (6-q)*(-0.5)+(q-5)*(-0.6) = -(0.1*q) by ring] at ht
  linarith only [h5,h6,ht,mul_le_mul_of_nonneg_left he5 (sub_nonneg.mpr h6),
    mul_le_mul_of_nonneg_left he6 (sub_nonneg.mpr h5)]

end Selection
