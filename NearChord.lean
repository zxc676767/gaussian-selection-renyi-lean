import NearAnchor

/-! Uniform chord estimates about the mode of a one-factor tilt.
For the integration by parts below the weight is chosen to be bounded. -/
noncomputable section
open Real Set
namespace Selection

def nearH (r : ℝ) := 1 + r^2/9

theorem nearH_pos (r : ℝ) : 0 < nearH r := by unfold nearH; positivity

theorem near_growth {f : ℝ → ℝ} (hf : StrictConcaveOn ℝ univ f) (hm : Monotone f)
    (h0 : f 0 = 0) (h3 : 0.48 ≤ f 3) (r : ℝ) (hr : 0 ≤ r) :
    0.16*r ≤ f r * nearH r ∧ f (-r) * nearH r ≤ -(0.16*r) := by
  have hH : 1 ≤ nearH r := by unfold nearH; exact le_add_of_nonneg_right (by positivity)
  have hN : 0 ≤ f r := h0.symm.trans_le (hm hr)
  have hP : f (-r) ≤ 0 := (hm (neg_nonpos.mpr hr)).trans_eq h0
  rcases hr.eq_or_lt with e|hpos
  · subst r
    simp [h0]
  constructor
  · rcases lt_or_ge r 3 with hu|hu
    · apply le_trans _ (le_mul_of_one_le_right hN hH)
      have h := hf.secant_strict_mono (mem_univ 0) (mem_univ r) (mem_univ 3)
        hpos.ne' (by norm_num) hu
      rw [h0,sub_zero,sub_zero,sub_zero,sub_zero,div_lt_div_iff₀ (by norm_num) hpos] at h
      linarith only [h,mul_le_mul_of_nonneg_right h3 hr]
    have h := mul_le_mul_of_nonneg_right (h3.trans (hm hu)) (nearH_pos r).le
    unfold nearH at h ⊢
    linarith only [h,sq_nonneg (r-1.5)]
  have hneg := neg_lt_zero.mpr hpos
  have h := hf.slope_anti_adjacent (mem_univ (-r)) (mem_univ 3) hneg (by norm_num)
  rw [h0,sub_zero,sub_zero,zero_sub,zero_sub,neg_neg,div_lt_div_iff₀ (by norm_num) hpos] at h
  linarith only [h,mul_le_mul_of_nonneg_right h3 hr,mul_le_mul_of_nonpos_left hH hP]

theorem near_omega_inc {r : ℝ} (hr : 0 ≤ r) :
    Monotone (fun s => gaussianOmega (s+r)-gaussianOmega s) := by
  apply monotone_of_deriv_nonneg
  · exact fun t => (((gaussianOmega_deriv _).comp t
      ((hasDerivAt_id' t).add_const r)).sub (gaussianOmega_deriv t)).differentiableAt
  intro t
  have hd := (((gaussianOmega_deriv (t+r)).differentiableAt.hasDerivAt.comp t
    ((hasDerivAt_id' t).add_const r)).sub (gaussianOmega_deriv t).differentiableAt.hasDerivAt)
  simp only [Function.comp_def,mul_one] at hd
  rw [hd.deriv]
  exact sub_nonneg.mpr (neg_le_neg_iff.mp
    (strong_w_strict.antitone (show t ≤ t+r from le_add_of_nonneg_right hr)))

theorem near_left_growth (z : ℝ) (hz : 0 ≤ z) (r : ℝ) (hr : 0 ≤ r) :
    0.16*r ≤ (millsL z - millsL (z-r))*nearH r ∧
    (millsL z - millsL (z- -r))*nearH r ≤ -(0.16*r) := by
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
  apply near_growth (f := f)
    (hA.strictConcaveOn_univ_of_deriv (continuous_iff_continuousAt.mpr fun u => (hd u).continuousAt))
    (fun _ _ h => sub_le_sub_left (millsL_strict.monotone (sub_le_sub_left h z)) _)
    (by simp [f]) _ r hr
  have h : millsL (-3) < 0.31 := by
    have hV' := millsV_pos (-3)
    unfold millsV at hV'
    have he : gaussianOmega (-3) = millsL (-3) + 3 := by unfold millsL; ring
    rw [he] at hV'
    nlinarith
  have hs := near_omega_inc (show (0:ℝ) ≤ 3 by norm_num)
    (show -3 ≤ z-3 by linarith)
  simp only [neg_add_cancel,sub_add_cancel] at hs
  unfold f millsL
  unfold millsL at h
  linarith only [h,hs,strong_omega_zero.1]

theorem near_right_growth (z : ℝ) (hz : z ≤ 0) (r : ℝ) (hr : 0 ≤ r) :
    0.16*r ≤ (gaussianOmega z - gaussianOmega (z+r))*nearH r ∧
    (gaussianOmega z - gaussianOmega (z+ -r))*nearH r ≤ -(0.16*r) := by
  let f := fun u => gaussianOmega z - gaussianOmega (z+u)
  have hd (u : ℝ) : HasDerivAt f (-deriv gaussianOmega (z+u)) u := by
    simpa only [f,Function.comp_def,mul_one] using
      (((gaussianOmega_deriv (z+u)).differentiableAt.hasDerivAt.comp u
        ((hasDerivAt_id' u).const_add z)).const_sub (gaussianOmega z))
  have hA : StrictAnti (deriv f) := by
    intro a b hab
    rw [(hd a).deriv,(hd b).deriv]
    exact strong_w_strict (show z+a < z+b by linarith)
  apply near_growth (f := f)
    (hA.strictConcaveOn_univ_of_deriv (continuous_iff_continuousAt.mpr fun u => (hd u).continuousAt))
    (fun a b h => sub_le_sub_left (gaussianOmega_strictAnti.antitone (show z+a ≤ z+b by linarith)) _)
    (by simp [f]) _ r hr
  have h : gaussianOmega 3 < 0.31 := by
    have hV' := millsV_pos 3
    unfold millsV millsL at hV'
    nlinarith
  have hs := near_omega_inc (show (0:ℝ) ≤ 3 by norm_num) hz
  simp only [zero_add] at hs
  unfold f
  linarith only [h,hs,strong_omega_zero.1]

end Selection
