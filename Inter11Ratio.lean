import Full10Closed

noncomputable section
open Real Set Profiles
namespace Selection

variable {p q x y b β Λ : ℝ}

theorem inter11_exp_upper {z : ℝ} (hz : 0 ≤ z) (hh : z < 2) :
    exp z - 1 ≤ z/(1-z/2) := by
  rcases hz.eq_or_lt with h|h
  · rw [←h]; norm_num
  have hd : 0 < 1-z/2 := by linarith only [hh]
  have ht := localCut_log (div_pos h hd)
  rw [sub_le_iff_le_add,add_comm,← log_le_log_iff (exp_pos _) (by positivity),log_exp]
  refine le_trans ?_ ht.le
  rw [le_div_iff₀ (by positivity)]
  have he := div_mul_cancel₀ z hd.ne'
  linarith only [he]

theorem inter11_exp_five (hq : 6 ≤ q) : exp (-q) ≤ 0.005 := by
  rw [exp_neg,←one_div,div_le_iff₀ (exp_pos _)]
  have h1 : (200:ℝ) ≤ exp 6 := by
    rw [show (6:ℝ) = ↑(6:ℕ)*1 by norm_num,exp_nat_mul]
    exact (show (200:ℝ) ≤ 2.7^6 by norm_num).trans
      (pow_le_pow_left₀ (by norm_num) (by linarith only [exp_one_gt_d9]) _)
  linarith only [h1.trans (exp_le_exp.mpr hq)]

theorem inter11_pade_ratio (hp : 0 < p) (hu : p ≤ 0.53) :
    p*(exp p+1.005) ≤ 2.055*(exp p-1) := by
  have hh : 2.055+1.005*p ≤ (2.055-p)*(SharpGap.num p/SharpGap.den p) := by
    rw [←mul_div_assoc,le_div_iff₀ (SharpGap.den_pos _)]
    unfold SharpGap.num SharpGap.den
    linarith only [hp,sq_nonneg p,
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp.le hu 2) hp.le,
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp.le hu 3) hp.le]
  linarith only [hh.trans (mul_le_mul_of_nonneg_left (SharpGap.pade_exp p)
    (show 0 ≤ 2.055-p by linarith only [hu]))]

theorem inter11_pair_ratio (hp : 0 < p) (hq : 6 ≤ q) (hx : 0 < x) (h45 : x ≤ 0.45)
    (hb : 0 < β) (hb' : β ≤ 0.1) (h0 : 0 < b)
    (hn : b*exp p+b+b*exp (-q) = 1)
    (hh : b*exp p-b ≤ 0.566*x) :
    0.37 ≤ b ∧ exp (β*p)-1 ≤ 1.2*β*x := by
  have he := inter11_exp_five hq
  have h1 := mul_le_mul_of_nonneg_left he h0.le
  have hl : 0.37 ≤ b := by linarith only [hh,hn,h1,h45]
  have he' : exp p ≤ 1.69 := by
    apply le_of_mul_le_mul_left _ h0
    linarith only [hh,h45,hn,h1]
  have hu : p ≤ 0.53 := by
    have ht := SharpGap.pade_exp 0.53
    apply exp_le_exp.mp
    exact he'.trans ((show (1.69:ℝ) ≤ SharpGap.num 0.53/SharpGap.den 0.53 by
      norm_num [SharpGap.num, SharpGap.den]).trans ht)
  have hp' : p ≤ 1.164*x := by
    have ha := mul_le_mul_of_nonneg_left (inter11_pade_ratio hp hu) h0.le
    have ht : 1 ≤ b*(exp p+1.005) := by linarith only [hn,h1]
    linarith only [ha,mul_le_mul_of_nonneg_left ht hp.le,hx,hh]
  have hz : β*p ≤ 0.053 := by linarith only [mul_le_mul hb' hu hp.le (by norm_num)]
  have ht := inter11_exp_upper (mul_pos hb hp).le (by linarith only [hz])
  refine ⟨hl,ht.trans ?_⟩
  rw [div_le_iff₀ (by linarith only [hz])]
  linarith only [mul_le_mul_of_nonneg_left hp' hb.le,
    mul_le_mul_of_nonneg_left hz (mul_pos hb hx).le,mul_pos hb hx]

end Selection
