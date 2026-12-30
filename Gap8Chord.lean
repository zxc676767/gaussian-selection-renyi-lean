import Gap8Obstruction

/-! Quantitative chords about the mode of a single-factor tilt. -/
noncomputable section
open Real MeasureTheory Set Filter ProbabilityTheory
open scoped Topology
namespace Selection


theorem gap8_right_omega : 0.04 ≤ gaussianOmega 2.1 := by
  have hh := gaussianPhi_mul_omega 2.1
  rw [strong_pdf_id] at hh
  have hu := mul_le_mul_of_nonneg_right (gaussianPhi_le_one 2.1) (gaussianOmega_pos 2.1).le
  have h2 : 0.13 ≤ exp (-2) := by
    rw [exp_neg, ← one_div, le_div_iff₀ (exp_pos _)]
    rw [show exp 2 = exp 1 ^ 2 by rw [← exp_nat_mul];norm_num]
    linarith only [pow_le_pow_left₀ (exp_pos 1).le exp_one_lt_d9.le 2]
  have he' : 0.101 ≤ exp (-(2.1^2)/2) := by
    rw [show -(2.1^2)/2 = (-2:ℝ)+(-0.205) by norm_num,exp_add]
    exact (show (0.101:ℝ) ≤ 0.13*(-0.205+1) by norm_num).trans
      (mul_le_mul h2 (add_one_le_exp _) (by norm_num) (exp_pos _).le)
  linarith only [hh,hu,mul_le_mul strong_omega_zero.1.le he' (by norm_num)
    (show 0 ≤ gaussianOmega 0/2 by linarith only [strong_omega_zero.1])]

theorem gap8_left_omega : 2.14 ≤ gaussianOmega (-2.1) := by
  have hh := millsQ_pos (-2.1)
  unfold millsQ millsV at hh
  have he := millsL_pos (-2.1)
  by_contra! hbad
  have hu : millsL (-2.1) ≤ 0.04 := by unfold millsL; linarith
  linarith only [hh,pow_le_pow_left₀ he.le hu 2,
    mul_le_mul hu hbad.le (gaussianOmega_pos _).le (by norm_num)]

theorem gap8_growth {f : ℝ → ℝ} (hf : StrictConcaveOn ℝ univ f) (hm : Monotone f)
    (h0 : f 0 = 0) (h3 : 1.34 ≤ f 2.1) (r : ℝ) (hr : 0 ≤ r) :
    0.635*r ≤ f r * nearH r ∧ f (-r) ≤ -(0.635*r) := by
  have hH : 1 ≤ nearH r := by unfold nearH; exact le_add_of_nonneg_right (by positivity)
  have hN : 0 ≤ f r := h0.symm.trans_le (hm hr)
  rcases hr.eq_or_lt with e|hpos
  · subst r
    simp [h0]
  constructor
  · rcases lt_or_ge r 2.1 with hu|hu
    · apply le_trans _ (le_mul_of_one_le_right hN hH)
      have h := hf.secant_strict_mono (mem_univ 0) (mem_univ r) (mem_univ 2.1)
        hpos.ne' (by norm_num) hu
      rw [h0,sub_zero,sub_zero,sub_zero,sub_zero,div_lt_div_iff₀ (by norm_num) hpos] at h
      linarith only [h,hr,mul_le_mul_of_nonneg_right h3 hr]
    have h := mul_le_mul_of_nonneg_right (h3.trans (hm hu)) (nearH_pos r).le
    unfold nearH at h ⊢
    linarith only [h,sq_nonneg (r-3),hr]
  have hneg := neg_lt_zero.mpr hpos
  have h := hf.slope_anti_adjacent (mem_univ (-r)) (mem_univ 2.1) hneg (by norm_num)
  rw [h0,sub_zero,sub_zero,zero_sub,zero_sub,neg_neg,div_lt_div_iff₀ (by norm_num) hpos] at h
  linarith only [h,hr,mul_le_mul_of_nonneg_right h3 hr]

theorem gap8_left_growth (z : ℝ) (hz : 2.14 ≤ millsL z) (r : ℝ) (hr : 0 ≤ r) :
    0.635*r ≤ (millsL z - millsL (z-r))*nearH r ∧
    (millsL z - millsL (z- -r)) ≤ -(0.635*r) := by
  let f := fun u => millsL z - millsL (z-u)
  have hd (u : ℝ) : HasDerivAt f (millsV (z-u)) u := by
    simpa only [f,Function.comp_def,mul_neg,mul_one,neg_neg] using
      (((millsL_deriv (z-u)).comp u ((hasDerivAt_id' u).const_sub z)).const_sub (millsL z))
  have hV : StrictMono millsV := strictMono_of_deriv_pos fun t => by
    rw [(millsV_deriv t).deriv]
    exact mul_pos (gaussianOmega_pos _) (millsQ_pos _)
  have hA : StrictAnti (deriv f) := by
    intro a b hab
    rw [(hd a).deriv,(hd b).deriv]
    exact hV (sub_lt_sub_left hab z)
  apply gap8_growth (f := f)
    (hA.strictConcaveOn_univ_of_deriv (continuous_iff_continuousAt.mpr fun u => (hd u).continuousAt))
    (fun _ _ h => sub_le_sub_left (millsL_strict.monotone (sub_le_sub_left h z)) _)
    (by simp [f]) _ r hr
  unfold f
  rcases le_total z 2.1 with h|h
  · have he := millsL_strict.monotone (sub_nonpos.mpr h)
    change millsL (z-2.1) ≤ 0 + gaussianOmega 0 at he
    linarith only [hz,he,strong_omega_zero.2]
  have he := near_omega_inc (by norm_num : (0:ℝ) ≤ 2.1) (sub_nonneg.mpr h)
  simp only [zero_add,sub_add_cancel] at he
  unfold millsL
  linarith only [he,strong_omega_zero.2,gap8_right_omega]

theorem gap8_right_growth (z : ℝ) (hz : 2.14 ≤ gaussianOmega z) (r : ℝ) (hr : 0 ≤ r) :
    0.635*r ≤ (gaussianOmega z - gaussianOmega (z+r))*nearH r ∧
    (gaussianOmega z - gaussianOmega (z+ -r)) ≤ -(0.635*r) := by
  let f := fun u => gaussianOmega z - gaussianOmega (z+u)
  have hd (u : ℝ) : HasDerivAt f (-deriv gaussianOmega (z+u)) u := by
    simpa only [f,Function.comp_def,mul_one] using
      (((gaussianOmega_deriv (z+u)).differentiableAt.hasDerivAt.comp u
        ((hasDerivAt_id' u).const_add z)).const_sub (gaussianOmega z))
  have hA : StrictAnti (deriv f) := by
    intro a b hab
    rw [(hd a).deriv,(hd b).deriv]
    exact strong_w_strict (show z+a < z+b by linarith)
  apply gap8_growth (f := f)
    (hA.strictConcaveOn_univ_of_deriv (continuous_iff_continuousAt.mpr fun u => (hd u).continuousAt))
    (fun a b h => sub_le_sub_left (gaussianOmega_strictAnti.antitone (show z+a ≤ z+b by linarith)) _)
    (by simp [f]) _ r hr
  unfold f
  rcases le_total (-2.1) z with h|h
  · have he := gaussianOmega_strictAnti.antitone (show 0 ≤ z+2.1 by linarith)
    linarith only [hz,he,strong_omega_zero.2]
  have he := near_omega_inc (by norm_num : (0:ℝ) ≤ 2.1) h
  dsimp only at he
  rw [show (-2.1:ℝ)+2.1 = 0 by norm_num] at he
  linarith only [he,strong_omega_zero.2,gap8_left_omega]

end Selection
