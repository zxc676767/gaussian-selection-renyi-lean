import Full10Closed

noncomputable section
open Real Set Profiles
namespace Selection

variable {β p q x y b S Λ : ℝ}

theorem inter11_chord_lower (hb : 0 < β) (hb' : β ≤ 0.1) (_hq : 0 < q) :
    10*(1-exp (-(0.1*q))) ≤ (1-exp (-(β*q)))/β := by
  have hh := convexOn_exp.2 (mem_univ (-(0.1*q))) (mem_univ (0:ℝ))
    (show 0 ≤ 10*β by positivity) (show 0 ≤ 1-10*β by linarith only [hb'])
    (by ring : 10*β+(1-10*β) = 1)
  simp only [smul_eq_mul,mul_zero,add_zero,exp_zero,mul_one,
    show 10*β * -(0.1*q) = -(β*q) by ring] at hh
  rw [le_div_iff₀ hb]
  linarith only [hh]

theorem inter11_tail_lower (h9 : 9 ≤ q) (h16 : q ≤ 16) :
    1.22*((q+10)/4) ≤ 10*(1-exp (-(0.1*q))) := by
  have he9 : exp (-0.9) ≤ 0.412 := by
    rw [exp_neg,←one_div,div_le_iff₀ (exp_pos _)]
    have h : (1.22:ℝ) ≤ exp 0.2 := by
      exact le_trans (by norm_num [SharpGap.num,SharpGap.den]) (SharpGap.pade_exp _)
    have hb := mul_le_mul (pow_le_pow_left₀ (by norm_num) h 4)
      (add_one_le_exp 0.1) (by norm_num) (by positivity)
    rw [←exp_nat_mul,←exp_add] at hb
    norm_num at hb
    linarith only [hb]
  have he16 : exp (-1.6) ≤ 0.205 := by
    rw [exp_neg,←one_div,div_le_iff₀ (exp_pos _)]
    have h : (1.22:ℝ) ≤ exp 0.2 := by
      exact le_trans (by norm_num [SharpGap.num,SharpGap.den]) (SharpGap.pade_exp _)
    have hb := pow_le_pow_left₀ (by norm_num) h 8
    rw [←exp_nat_mul] at hb
    norm_num at hb
    linarith only [hb]
  have ht := convexOn_exp.2 (mem_univ (-0.9:ℝ)) (mem_univ (-1.6:ℝ))
    (show 0 ≤ (16-q)/7 by linarith only [h16]) (show 0 ≤ (q-9)/7 by linarith only [h9])
    (by ring : (16-q)/7 + (q-9)/7 = 1)
  simp only [smul_eq_mul, show (16-q)/7*(-0.9)+(q-9)/7*(-1.6) = -(0.1*q) by ring] at ht
  linarith only [h9,h16,ht,mul_le_mul_of_nonneg_left he9 (sub_nonneg.mpr h16),
    mul_le_mul_of_nonneg_left he16 (sub_nonneg.mpr h9)]

theorem inter11_tail (hb : 0 < β) (hb' : β ≤ 0.1)
    (h9 : 9 ≤ q) (h16 : q ≤ 16) (hp : p ≤ 0.134)
    (hb0 : 0 < b) (_hy : 0 < y) (hS : 0 < S)
    (hn : b*exp p+b+b*exp (-q) = 1)
    (hc : b*exp (-q) ≤ (0.4/2)^2*exp (3*2^2-2*2*y))
    (hs : S*b ≤ 1/√π) (hD : 1 < Λ*S)
    (hy' : β*y = Λ*(1-exp (-(β*q)))) : False := by
  have hp1 : exp p ≤ 1.145 := by
    rw [← log_le_log_iff (exp_pos _) (by norm_num),log_exp]
    have h := localCut_log (by norm_num : (0:ℝ) < 0.145)
    rw [show (1:ℝ)+0.145 = 1.145 by norm_num] at h
    linarith only [hp,h]
  have h9' : exp (-q) ≤ 0.005 := by
    rw [exp_neg,←one_div,div_le_iff₀ (exp_pos _)]
    have h1 : (200:ℝ) ≤ exp 9 := by
      rw [show (9:ℝ) = ↑(9:ℕ)*1 by norm_num,exp_nat_mul]
      exact (show (200:ℝ) ≤ 2^9 by norm_num).trans
        (pow_le_pow_left₀ (by norm_num) (by linarith only [exp_one_gt_d9]) _)
    linarith only [h1.trans (exp_le_exp.mpr h9)]
  have hb1 : 1/2.15 ≤ b := by
    linarith only [hn,mul_le_mul_of_nonneg_left hp1 hb0.le,
      mul_le_mul_of_nonneg_left h9' hb0.le]
  have hS' : S ≤ 1.22 := by
    have hpi : (1.77:ℝ) < √π := (lt_sqrt (by norm_num)).mpr (by linarith [pi_gt_d2])
    have hh := hs.trans (one_div_le_one_div_of_le (by norm_num) hpi.le)
    linarith only [hh,mul_le_mul_of_nonneg_left hb1 hS.le]
  have h2 : y ≤ (q+10)/4 := by
    have hh : (0.4/2)^2 * exp 2 ≤ b := by
      rw [show (2:ℝ) = 1+1 by norm_num,exp_add]
      have hu := pow_le_pow_left₀ (exp_pos _).le exp_one_lt_d9.le 2
      linarith only [hu,hb1]
    have ha := (mul_le_mul_of_nonneg_right hh (exp_pos (-q)).le).trans hc
    rw [mul_assoc,← exp_add] at ha
    have hv := exp_le_exp.mp (le_of_mul_le_mul_left ha (by norm_num))
    linarith only [hv]
  have hq : 0 < q := by linarith only [h9]
  have hh := (inter11_tail_lower h9 h16).trans (inter11_chord_lower hb hb' hq)
  have hs' : (1-exp (-(β*q)))/β < y*S := by
    rw [div_lt_iff₀ hb]
    have hv := sub_pos.mpr (exp_lt_one_iff.mpr (neg_neg_of_pos (mul_pos hb hq)))
    linarith only [mul_lt_mul_of_pos_right hD hv,congrArg (·*S) hy']
  exact (hh.trans_lt hs').not_le (mul_le_mul h2 hS' hS.le (by linarith only [h9]) |>.trans_eq (mul_comm _ _))

end Selection
