import Inter11Ladder

noncomputable section
open Real Set Profiles
namespace Selection

theorem inter11_left_omega {a : ℝ} (ha : 1.5 ≤ a) (ha' : a ≤ 1.85) :
    a+0.05 ≤ millsL a ∧ millsL (a-1.5) ≤ 0.8+0.51*(a-1.5) := by
  constructor
  · have hh := gaussianPhi_mul_omega a
    rw [strong_pdf_id] at hh
    have h2 : 1/7.5 ≤ exp (-(a^2)/2) := by
      rw [neg_div,exp_neg,←one_div]
      apply one_div_le_one_div_of_le (exp_pos _)
      refine le_trans (exp_le_exp.mpr (show a^2/2 ≤ 1+1 by
        linarith only [pow_le_pow_left₀ (show 0 ≤ a by linarith only [ha]) ha' 2])) ?_
      rw [exp_add,←sq]
      linarith only [pow_le_pow_left₀ (exp_pos _).le exp_one_lt_d9.le 2]
    unfold millsL
    linarith only [hh,mul_le_mul strong_omega_zero.1.le h2 (by norm_num)
      (half_pos (gaussianOmega_pos 0)).le,mul_le_mul_of_nonneg_right
        (gaussianPhi_le_one a) (gaussianOmega_pos a).le]
  have hl : millsL 0 ≤ 0.8 := by unfold millsL;linarith only [strong_omega_zero.2]
  rcases ha.eq_or_lt with h|h
  · rw [←h,sub_self];linarith only [hl]
  obtain ⟨s,hs,he⟩ := exists_hasDerivAt_eq_slope millsL millsV (sub_pos.mpr h)
    (fun t _ => (millsL_deriv t).continuousAt.continuousWithinAt) (fun t _ => millsL_deriv t)
  have hv : millsV (1/2) ≤ 0.51 := by
    unfold millsV millsL
    linarith only [strong_omega_half,sq_nonneg (gaussianOmega (1/2)-0.497)]
  have hh := (moment_v_mono (show s ≤ 1/2 by linarith only [hs.2,ha'])).trans hv
  rw [he,div_le_iff₀ (by linarith only [h])] at hh
  linarith only [hh,hl]

theorem inter11_chord_general {a c d K : ℝ} (ha : 1.5 ≤ a) (ha' : a ≤ 1.85)
    (hl : 0.8+0.51*(a-1.5)+1.5*c ≤ K) (hu : K ≤ a+0.05)
    (hr : (0.51+1.5*d ≤ K ∧ 0.51+1.5*d ≤ 1.5) ∨
      (0.8+1.5*d ≤ K ∧ 0.8+1.5*d ≤ 1.9)) : Gap9Chords K c d := by
  obtain ⟨h1,h2⟩ := inter11_left_omega ha ha'
  have h3 : millsL (a-1.5)+1.5*c ≤ K := by linarith only [h2,hl]
  have h4 := h3.trans (hu.trans h1)
  rcases hr with ⟨he,hf⟩|⟨he,hf⟩
  · have h5 : 1.5 ≤ gaussianOmega (-1) := by
      by_contra! h
      have hh := millsQ_pos (-1)
      unfold millsQ millsV millsL at hh
      have hp := millsL_pos (-1)
      unfold millsL at hp
      linarith only [hh,h,mul_nonneg (sub_nonneg.mpr h.le) hp.le]
    apply inter11_chord_bounds (b := -1) h3 h4
    · rw [show (-1:ℝ)+1.5 = 1/2 by norm_num]
      linarith only [moment_short_half,he]
    rw [show (-1:ℝ)+1.5 = 1/2 by norm_num]
    linarith only [moment_short_half,hf,h5]
  apply inter11_chord_bounds (b := -1.5) h3 h4
  · rw [neg_add_cancel]
    linarith only [strong_omega_zero.2,he]
  rw [neg_add_cancel]
  linarith only [strong_omega_zero.2,hf,inter11_omega_low]

theorem inter11_step15 {s z C K c d : ℝ} (hc : 0 < c) (hd : 0 < d)
    (hC : c+d+1/3 ≤ C*c*d) (hh : Gap9Chords K c d)
    (he : millsL z = gaussianOmega (z-s)) (hl : K ≤ millsL z) :
    1 ≤ C*(deriv (gaussianM (nearUniform 1) 0) s -
      (gaussianM (nearUniform 1) 0 s-millsL z)^2) :=
  short9_stein (fun r => gap9_stein_point hc hd hC hh s z r hl he)

end Selection
