import Full10Closed

noncomputable section
open Real Set Profiles
namespace Selection

theorem inter11_chord_bounds {c d a b K : ℝ}
    (hl1 : millsL (a-1.5)+1.5*c ≤ K)
    (hl2 : millsL (a-1.5)+1.5*c ≤ millsL a)
    (hr1 : gaussianOmega (b+1.5)+1.5*d ≤ K)
    (hr2 : gaussianOmega (b+1.5)+1.5*d ≤ gaussianOmega b) :
    Gap9Chords K c d := by
  intro z w hz hw
  constructor
  · rcases le_total z a with h|h
    · linarith only [hl1,hz,millsL_strict.monotone (sub_le_sub_right h 1.5)]
    have hi := near_omega_inc (show (0:ℝ) ≤ 1.5 by norm_num) (sub_le_sub_right h 1.5)
    dsimp only at hi
    rw [sub_add_cancel,sub_add_cancel] at hi
    unfold millsL at hl2 ⊢
    linarith only [hi,hl2]
  rcases le_total b w with h|h
  · linarith only [hr1,hz,hw,gaussianOmega_strictAnti.antitone (show b+1.5 ≤ w+1.5 by linarith only [h])]
  have hi := near_omega_inc (show (0:ℝ) ≤ 1.5 by norm_num) h
  dsimp only at hi
  linarith only [hi,hr2]

theorem inter11_chord1 : Gap9Chords 1.3 0.33 0.52 := by
  have h1 : 1.5 ≤ gaussianOmega (-1) := by
    by_contra! h
    have hh := millsQ_pos (-1)
    unfold millsQ millsV millsL at hh
    have hp := millsL_pos (-1)
    unfold millsL at hp
    linarith only [hh,h,mul_nonneg (sub_nonneg.mpr h.le) hp.le]
  apply inter11_chord_bounds (a := 1.5) (b := -1)
  · rw [sub_self]
    unfold millsL
    linarith only [strong_omega_zero.2]
  · rw [sub_self]
    unfold millsL
    linarith only [strong_omega_zero.2,gaussianOmega_pos 1.5]
  · rw [show (-1:ℝ)+1.5 = 1/2 by norm_num]
    linarith only [moment_short_half]
  rw [show (-1:ℝ)+1.5 = 1/2 by norm_num]
  linarith only [moment_short_half,h1]

theorem inter11_chord2 : Gap9Chords 1.5 0.466 0.655 := by
  have h1 : 1.5 ≤ gaussianOmega (-1) := by
    by_contra! h
    have hh := millsQ_pos (-1)
    unfold millsQ millsV millsL at hh
    have hp := millsL_pos (-1)
    unfold millsL at hp
    linarith only [hh,h,mul_nonneg (sub_nonneg.mpr h.le) hp.le]
  apply inter11_chord_bounds (a := 1.5) (b := -1)
  · rw [sub_self]
    unfold millsL
    linarith only [strong_omega_zero.2]
  · rw [sub_self]
    unfold millsL
    linarith only [strong_omega_zero.2,gaussianOmega_pos 1.5]
  · rw [show (-1:ℝ)+1.5 = 1/2 by norm_num]
    linarith only [moment_short_half]
  rw [show (-1:ℝ)+1.5 = 1/2 by norm_num]
  linarith only [moment_short_half,h1]

theorem inter11_omega_low : 1.9 ≤ gaussianOmega (-1.5) := by
  by_contra! h
  have hh := millsQ_pos (-1.5)
  unfold millsQ millsV millsL at hh
  have hp := millsL_pos (-1.5)
  unfold millsL at hp
  linarith only [hh,h,mul_nonneg (sub_nonneg.mpr h.le) hp.le]

theorem inter11_quarter : millsL 0.25 ≤ 0.93 := by
  obtain ⟨s,hs,he⟩ := exists_hasDerivAt_eq_slope millsL millsV
    (by norm_num : (0:ℝ) < 0.25)
    (fun t _ => (millsL_deriv t).continuousAt.continuousWithinAt) (fun t _ => millsL_deriv t)
  have hv : millsV (1/2) ≤ 0.51 := by
    unfold millsV millsL
    linarith only [strong_omega_half,sq_nonneg (gaussianOmega (1/2)-0.497)]
  have hh := (moment_v_mono (show s ≤ 1/2 by linarith only [hs.2])).trans hv
  rw [he,div_le_iff₀ (by norm_num)] at hh
  have hl : millsL 0 ≤ 0.8 := by unfold millsL;linarith only [strong_omega_zero.2]
  linarith only [hh,hl]

theorem inter11_chord3 : Gap9Chords 1.88 0.54 0.72 := by
  refine inter11_chord_bounds (a := 1.75) (b := -1.5) ?_ ?_ ?_ ?_
  · rw [show (1.75:ℝ)-1.5 = 0.25 by norm_num]
    linarith only [inter11_quarter]
  · rw [show (1.75:ℝ)-1.5 = 0.25 by norm_num]
    have hh : 1.75 ≤ millsL 1.75 := le_add_of_nonneg_right (gaussianOmega_pos _).le
    linarith only [inter11_quarter,hh]
  · rw [neg_add_cancel]
    linarith only [strong_omega_zero.2]
  rw [neg_add_cancel]
  linarith only [strong_omega_zero.2,inter11_omega_low]

theorem inter11_chord4 : Gap9Chords 2 0.66 0.73 := by
  refine inter11_chord_bounds (a := 2) (b := -1.5) ?_ ?_ ?_ ?_
  · rw [show (2:ℝ)-1.5 = 1/2 by norm_num]
    unfold millsL
    linarith only [moment_short_half]
  · rw [show (2:ℝ)-1.5 = 1/2 by norm_num]
    unfold millsL
    linarith only [moment_short_half,gaussianOmega_pos 2]
  · rw [neg_add_cancel]
    linarith only [strong_omega_zero.2]
  rw [neg_add_cancel]
  linarith only [strong_omega_zero.2,inter11_omega_low]

end Selection
