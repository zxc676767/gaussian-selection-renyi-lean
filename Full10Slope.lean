import Full10Split

/-! Explicit tangent bounds for the upper two score ranges. -/
noncomputable section
open Set Real MeasureTheory ProbabilityTheory Filter
open scoped Topology
namespace Selection

theorem full10_slope_mid {z w : ℝ} (hz : 3.1 ≤ millsL z) (he : millsL z = gaussianOmega w) :
    0.96 ≤ millsV z ∧ 0.9 ≤ 1-millsV w := by
  constructor
  · have h3 : gaussianOmega 3 < 0.01 :=
      moment_short_far (k := 36) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hz3 : 3 ≤ z := by
      by_contra! hbad
      have hl := millsL_strict hbad
      unfold millsL at hl hz
      linarith only [hl,hz,h3]
    apply le_trans _ (full10_mono.monotone hz3)
    have hu : millsL 3 ≤ 3.01 := by unfold millsL; linarith only [h3]
    unfold millsV
    linarith only [mul_le_mul hu h3.le (gaussianOmega_pos _).le (by norm_num)]
  have hw : w ≤ -2.7 := by
    have hv := millsV_pos w
    unfold millsV at hv
    have hl := mul_le_mul_of_nonneg_left (hz.trans_eq he) (millsL_pos w).le
    have hh : millsL w ≤ 0.4 := by linarith only [hv,hl]
    unfold millsL at hh
    linarith only [hh,hz,he]
  have hl : 3 ≤ gaussianOmega (-2.7) := by
    by_contra! hbad
    have h := millsQ_pos (-2.7)
    unfold millsQ millsV at h
    have hu : millsL (-2.7) ≤ 0.3 := by unfold millsL; linarith only [hbad]
    linarith only [h,pow_le_pow_left₀ (millsL_pos _).le hu 2,
      mul_le_mul hu hbad.le (gaussianOmega_pos _).le (by norm_num)]
  have hn : 0.3 ≤ millsL (-2.7) := by unfold millsL; linarith only [hl]
  apply le_trans _ (sub_le_sub_left (full10_mono.monotone hw) 1)
  unfold millsV
  linarith only [mul_le_mul hn hl (by norm_num) (millsL_pos _).le]

theorem full10_slope_high {z w : ℝ} (hz : 3.53 ≤ millsL z) (he : millsL z = gaussianOmega w) :
    0.995 ≤ millsV z ∧ 0.9288 ≤ 1-millsV w ∧
    1.5*0.9626 ≤ millsL z-millsL (z-1.5) := by
  have h3 : gaussianOmega 3.5 < 0.001 :=
    moment_short_far (k := 49) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hz3 : 3.5 ≤ z := by
    by_contra! hbad
    have hl := millsL_strict hbad
    unfold millsL at hl hz
    linarith only [hl,hz,h3]
  refine ⟨?_,?_,?_⟩
  · apply le_trans _ (full10_mono.monotone hz3)
    have hu : millsL 3.5 ≤ 3.501 := by unfold millsL; linarith only [h3]
    unfold millsV
    linarith only [mul_le_mul hu h3.le (gaussianOmega_pos _).le (by norm_num)]
  · have hw : w ≤ -3.24 := by
      have hv := millsV_pos w
      unfold millsV at hv
      have hl := mul_le_mul_of_nonneg_left (hz.trans_eq he) (millsL_pos w).le
      have hh : millsL w ≤ 0.29 := by linarith only [hv,hl]
      unfold millsL at hh
      linarith only [hh,hz,he]
    have hl : 3.505 ≤ gaussianOmega (-3.24) := by
      by_contra! hbad
      have h := millsQ_pos (-3.24)
      unfold millsQ millsV at h
      have hu : millsL (-3.24) ≤ 0.265 := by unfold millsL; linarith only [hbad]
      linarith only [h,pow_le_pow_left₀ (millsL_pos _).le hu 2,
        mul_le_mul hu hbad.le (gaussianOmega_pos _).le (by norm_num)]
    have hn : 0.265 ≤ millsL (-3.24) := by unfold millsL; linarith only [hl]
    apply le_trans _ (sub_le_sub_left (full10_mono.monotone hw) 1)
    unfold millsV
    linarith only [mul_le_mul hn hl (by norm_num) (millsL_pos _).le]
  have hw := gaussianOmega_strictAnti.antitone (show 2 ≤ z-1.5 by linarith)
  unfold millsL
  linarith only [hw,moment_short_two,gaussianOmega_pos z]

end Selection
