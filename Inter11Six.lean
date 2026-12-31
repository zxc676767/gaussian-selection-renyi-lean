import Inter11Ratio
import Inter11Tail

noncomputable section
open Real Set Profiles
namespace Selection

variable {x y q β p b Λ : ℝ}

theorem inter11_six_offset (hx : 0 < x) (_hy : 0 < y)
    (hq : 6 ≤ q) (hu : q ≤ 9) (hyq : y^2 ≤ 4*q)
    (he : exp (3*q/4) ≤ 1+y/x*(2+q)) :
    x ≤ 0.45 := by
  have he' : (89:ℝ) ≤ exp 4.5 := by
    have ht := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2.718)
      (show (2.718:ℝ) ≤ exp 1 by linarith only [exp_one_gt_d9]) 9
    rw [←exp_nat_mul] at ht
    apply le_of_pow_le_pow_left₀ (by decide : (2:ℕ) ≠ 0) (by positivity)
    rw [←exp_nat_mul]
    norm_num at ht ⊢
    linarith only [ht]
  have hh : 89*(3*q/4-4.5+1) ≤ 1+y/x*(2+q) := by
    refine le_trans ?_ he
    have ht := mul_le_mul he' (add_one_le_exp (3*q/4-4.5))
      (by linarith only [hq]) (exp_pos _).le
    rwa [←exp_add,show 4.5+(3*q/4-4.5) = 3*q/4 by ring] at ht
  have hy' : y ≤ q-1.1 := by
    linarith only [hyq,hq,sq_nonneg (y-4.9)]
  rw [div_mul_eq_mul_div] at hh
  have hh' := (le_div_iff₀ hx).mp (show 89*(3*q/4-4.5+1)-1 ≤ y*(2+q)/x by linarith only [hh])
  by_contra! hbad
  linarith only [hh',hq,hu,
    mul_le_mul_of_nonneg_left hbad.le (show 0 ≤ 89*(3*q/4-4.5+1)-1 by linarith only [hq]),
    mul_le_mul_of_nonneg_right hy' (show 0 ≤ 2+q by linarith only [hq]),
    mul_nonneg (sub_nonneg.mpr hq) (sub_nonneg.mpr hu)]

theorem inter11_six_lower (h6 : 6 ≤ q) (h9 : q ≤ 9) :
    1.2*((q+5.2)/3) < 10*(1-exp (-(0.1*q))) := by
  have he6 : exp (-0.6) ≤ 0.551 := by
    rw [exp_neg,← one_div,div_le_iff₀ (exp_pos _)]
    have h := SharpGap.pade_exp 0.6
    have hh : (1.82:ℝ) ≤ SharpGap.num 0.6/SharpGap.den 0.6 := by
      norm_num [SharpGap.num, SharpGap.den]
    linarith only [h,hh]
  have he9 : exp (-0.9) ≤ 0.42 := by
    rw [exp_neg,← one_div,div_le_iff₀ (exp_pos _)]
    have h := SharpGap.pade_exp 0.9
    have hh : (2.4:ℝ) ≤ SharpGap.num 0.9/SharpGap.den 0.9 := by
      norm_num [SharpGap.num, SharpGap.den]
    linarith only [h,hh]
  have ht := convexOn_exp.2 (mem_univ (-0.6:ℝ)) (mem_univ (-0.9:ℝ))
    (show 0 ≤ (9-q)/3 by linarith only [h9]) (show 0 ≤ (q-6)/3 by linarith only [h6])
    (by ring : (9-q)/3 + (q-6)/3 = 1)
  simp only [smul_eq_mul,show (9-q)/3*(-0.6)+(q-6)/3*(-0.9) = -(0.1*q) by ring] at ht
  linarith only [h6,h9,ht,mul_le_mul_of_nonneg_left he6 (sub_nonneg.mpr h9),
    mul_le_mul_of_nonneg_left he9 (sub_nonneg.mpr h6)]

theorem inter11_six_test (hp : 0 < p) (h6 : 6 ≤ q) (h9 : q ≤ 9)
    (hx : 0 < x) (h45 : x ≤ 0.45) (hy : 0 < y)
    (hb : 0 < β) (hb' : β ≤ 0.1) (h0 : 0 < b)
    (hn : b*exp p+b+b*exp (-q) = 1) (hh : b*exp p-b ≤ 0.566*x)
    (hcone : b*exp (-q) ≤ (0.4/1.5)^2*exp (3*1.5^2-2*1.5*y))
    (hL : 0 < Λ) (hx' : β*x = Λ*(exp (β*p)-1))
    (hy' : β*y = Λ*(1-exp (-(β*q)))) : False := by
  obtain ⟨hl,hp'⟩ := inter11_pair_ratio hp h6 hx h45 hb hb' h0 hn hh
  have hyq : y ≤ (q+5.2)/3 := by
    have ht := inter11_exp_upper (by norm_num : (0:ℝ) ≤ 0.55) (by norm_num)
    have hh' : (0.4/1.5)^2*exp 1.55 ≤ b := by
      rw [show (1.55:ℝ)=1+0.55 by norm_num,exp_add]
      have h1 : exp 0.55 ≤ 1.76 := by linarith only [ht]
      linarith only [hl,mul_le_mul exp_one_lt_d9.le h1 (exp_pos _).le (by norm_num)]
    have ha := (mul_le_mul_of_nonneg_right hh' (exp_pos (-q)).le).trans hcone
    rw [mul_assoc,← exp_add] at ha
    have hv := exp_le_exp.mp (le_of_mul_le_mul_left ha (by norm_num))
    linarith only [hv]
  have hq : 0 < q := by linarith only [h6]
  have hz := (inter11_six_lower h6 h9).trans_le (inter11_chord_lower hb hb' hq)
  have h1 : 1 ≤ Λ*1.2 := by
    apply le_of_mul_le_mul_right _ (mul_pos hb hx)
    linarith only [mul_le_mul_of_nonneg_left hp' hL.le,hx']
  have hh' := (lt_div_iff₀ hb).mp hz
  linarith only [mul_lt_mul_of_pos_left hh' hL,hy',mul_le_mul_of_nonneg_right h1
    (mul_pos hb hy).le, mul_le_mul_of_nonneg_left hyq (mul_pos hb hL).le]

end Selection
