import Run18Rise

/-! Keep the rising and falling gaps in a single product estimate. -/
noncomputable section
open Real SharpGap
namespace Selection

variable {c d e S U T R v : ℝ}

theorem sharp18_product (hd : 0 ≤ d) (he : 0 ≤ e) (hc : 0 < c)
    (hl : rise d c ≤ fall e v) : e*c*(1+c*d/2) < 1 := by
  have hr : c*(1+c*d/2) ≤ rise d c := by
    rcases hd.eq_or_lt with hz|hz
    · rw [←hz,rise,if_pos rfl]
      simp
    rw [rise,if_neg hz.ne',le_div_iff₀ hz]
    linarith only [rank_exp_quadratic (mul_pos hz hc)]
  rcases he.eq_or_lt with hz|hz
  · rw [←hz,zero_mul,zero_mul]
    exact one_pos
  have hh := hr.trans hl
  rw [fall,if_neg hz.ne',le_div_iff₀ hz] at hh
  linarith only [hh,exp_pos (-(e*v))]

theorem sharp18_transport (hd : 0 ≤ d) (he : 0 ≤ e) (hc : 0 < c)
    (hl : e*c*(1+c*d/2) < 1) (hs : S ≤ U+d/2) (ht : S ≤ T) (hu : U ≤ T)
    (hv : 1 ≤ R*c*(1+c*(T-U))) : S+e < T+R := by
  have hc' : e*c < 1 := by
    linarith only [hl,mul_nonneg (mul_nonneg he hc.le) (mul_nonneg hc.le hd)]
  have hm : (e-(T-S))*c*(1+c*(T-U)) < 1 := by
    linarith only [hl,
      mul_le_mul_of_nonneg_left hs (show 0 ≤ e*c^2 by positivity),
      mul_nonneg (sub_nonneg.mpr ht) (show 0 ≤ c*(1-e*c) from
        mul_nonneg hc.le (sub_nonneg.mpr hc'.le)),
      mul_nonneg (mul_nonneg (sub_nonneg.mpr ht) (sq_nonneg c)) (sub_nonneg.mpr hu)]
  have hp : 0 < 1+c*(T-U) :=
    add_pos_of_pos_of_nonneg one_pos (mul_nonneg hc.le (sub_nonneg.mpr hu))
  have hh := lt_of_mul_lt_mul_right (lt_of_mul_lt_mul_right (hm.trans_le hv) hp.le) hc.le
  linarith only [hh]

end Selection
