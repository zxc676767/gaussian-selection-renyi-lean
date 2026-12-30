import Gap8Cent

/-! The Mills correction for all scores at least four. -/
noncomputable section
open Real MeasureTheory Set Filter ProbabilityTheory
open scoped Topology
namespace Selection


theorem gap9_correction {m : ℝ} (hm : 4 ≤ m) (t : ℝ) :
    m*(gaussianOmega t * millsQ t) + (3*m*(millsL t-m)+4)*(1-millsV t) ≤ 1/3 := by
  have hm0 : 0 < m := by linarith
  have h0 := millsL_pos t
  have hw := gaussianOmega_pos t
  have h : m*(gaussianOmega t * millsQ t) + (3*m*(millsL t-m)+4)*(1-millsV t)
      ≤ (m*(4*millsL t-3*m)+4)*(millsL t*gaussianOmega t) := by
    have hh := mul_nonneg (mul_pos hm0 hw).le (millsV_pos t).le
    unfold millsQ
    unfold millsV at hh ⊢
    linarith only [hh]
  refine h.trans ?_
  rcases le_total (millsL t) (11/4) with he|he
  · have hu : m*(4*millsL t-3*m)+4 ≤ 0 := by
      linarith only [mul_le_mul_of_nonneg_left he hm0.le,hm,
        mul_le_mul_of_nonneg_left hm hm0.le]
    exact le_trans (mul_nonpos_of_nonpos_of_nonneg hu (mul_pos h0 hw).le) (by norm_num)
  rcases le_total (millsL t) 3 with hc|hc
  · have hu : m*(4*millsL t-3*m)+4 ≤ 0.55*(millsL t)^2 := by
      linarith only [mul_le_mul_of_nonneg_left hc hm0.le,mul_le_mul_of_nonneg_left hm hm0.le,
        pow_le_pow_left₀ (show (0:ℝ) ≤ 11/4 by norm_num) he 2]
    have hcut := gap8_cube_cut (u := 2.694) (a := 0.026)
      (by norm_num) (by norm_num) (gap8_cut_omega (k := 3) (by norm_num)
        (by norm_num) (by norm_num)) (show 2.694+0.056 ≤ millsL t by linarith)
    linarith only [mul_le_mul_of_nonneg_right hu (mul_pos h0 hw).le,hcut]
  rcases le_total (millsL t) 3.5 with hd|hd
  · have hu : m*(4*millsL t-3*m)+4 ≤ (millsL t)^2 := by
      have ha := mul_nonneg (sub_nonneg.mpr hm)
        (show 0 ≤ 3*m+12-4*millsL t by linarith only [hm,hd])
      linarith only [ha,hd,sq_nonneg (millsL t-3.5)]
    have hcut := gap8_cube_cut (u := 2.944) (a := 0.012)
      (by norm_num) (by norm_num) (gap8_cut_omega (k := 4) (by norm_num)
        (by norm_num) (by norm_num)) (show 2.944+0.056 ≤ millsL t by linarith)
    linarith only [mul_le_mul_of_nonneg_right hu (mul_pos h0 hw).le,hcut]
  have hu : m*(4*millsL t-3*m)+4 ≤ 2*(millsL t)^2 := by
    linarith only [sq_nonneg (3*m-2*millsL t),
      pow_le_pow_left₀ (show (0:ℝ) ≤ 3.5 by norm_num) hd 2]
  have hcut := gap8_cube_cut (u := 3.444) (a := 0.0029)
    (by norm_num) (by norm_num) (gap8_cut_omega (k := 5) (by norm_num)
      (by norm_num) (by norm_num)) (show 3.444+0.056 ≤ millsL t by linarith)
  linarith only [mul_le_mul_of_nonneg_right hu (mul_pos h0 hw).le,hcut]

end Selection
