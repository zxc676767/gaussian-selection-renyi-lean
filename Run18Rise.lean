import Run18Envelope

/-! A lower barrier for the rising secant at half the previous
quadratic threshold. -/
noncomputable section
open Real SharpGap Set
namespace Selection

variable {b d S U V z : ℝ}

theorem sharp18_exp (hz : 2 ≤ z) : 1+z+z^2 < exp z := by
  have he : 7 < exp 2 := by
    rw [show (2:ℝ) = 1+1 by norm_num,exp_add]
    have h : (2.7:ℝ) < exp 1 := by linarith only [exp_one_gt_d9]
    linarith only [mul_self_lt_mul_self (by norm_num) h]
  have hh := quadratic_le_exp_of_nonneg (sub_nonneg.mpr hz)
  have he' := mul_lt_mul_of_pos_right he (exp_pos (z-2))
  rw [←exp_add,show 2+(z-2)=z by ring] at he'
  linarith only [hh,he',hz,sq_nonneg (z-2)]

theorem sharp18_rise (hd : 0 < d) (hs : 0 < S) (hb : 0 < b)
    (hc : 9/2 ≤ b*S^2) (hu : S ≤ U+d/2) (hq : d/4 ≤ U) : b*S < rise d (b*U) := by
  have hh : S/3 ≤ U := by linarith only [hu,hq]
  have hp : 0 < U := by linarith only [hs,hh]
  have hl := mul_le_mul_of_nonneg_left hu (show 0 ≤ d*b by positivity)
  rw [rise,if_neg hd.ne',lt_div_iff₀ hd]
  rcases le_total (S/2) U with h|h
  · have hm : 1 ≤ b*U^2 := by
      linarith only [hc,mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h 2) hb.le]
    linarith only [rank_exp_quadratic (show 0 < d*(b*U) by positivity),hl,
      mul_le_mul_of_nonneg_left hm (show 0 ≤ d^2*b by positivity)]
  have hm : 1/2 ≤ b*U^2 := by
    linarith only [hc,mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hh 2) hb.le]
  have ha : 2*S^2/9 ≤ U*(S-U) := by
    linarith only [mul_nonneg (sub_nonneg.mpr hh)
      (show 0 ≤ 2*S/3-U by linarith only [h,hs])]
  have hz : 2 ≤ d*(b*U) := by
    linarith only [hc,mul_le_mul_of_nonneg_left ha hb.le,
      mul_le_mul_of_nonneg_left hu (show 0 ≤ b*U by positivity)]
  linarith only [sharp18_exp hz,hl,mul_le_mul_of_nonneg_left hm (show 0 ≤ d^2*b by positivity)]

theorem sharp18_fall (he : 0 < d) (hs : 0 < S) (hb : 0 < b)
    (hc : 9/2 ≤ b*S^2) (hv : V ≤ S+d/2) : fall d (b*V) < b*S := by
  have hm : d*(b*V) < d*(b*S) + (d*(b*S))^2/2 := by
    linarith only [mul_le_mul_of_nonneg_left hv (show 0 ≤ d*b by positivity),
      mul_lt_mul_of_pos_left (show 1 < b*S^2 by linarith) (show 0 < d^2*b by positivity)]
  rw [fall,if_neg he.ne',div_lt_iff₀ he]
  linarith only [(rank_fall_majorant (show 0 ≤ d*(b*S) by positivity)).trans_lt
    (exp_lt_exp.mpr (neg_lt_neg hm))]

end Selection
