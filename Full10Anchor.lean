import Full10Split

/-! An elementary four-step bootstrap for orders up to 12/11.
These estimates require no numerical integration. -/
noncomputable section
open Set Real MeasureTheory ProbabilityTheory Filter
open scoped Topology
namespace Selection

theorem full10_left {r z : ℝ} (hr : r ≤ z) :
    millsL r-millsL (r-1.5) ≤ millsL z-millsL (z-1.5) := by
  have h := near_omega_inc (show (0:ℝ) ≤ 1.5 by norm_num) (sub_le_sub_right hr 1.5)
  dsimp only at h
  rw [sub_add_cancel,sub_add_cancel] at h
  unfold millsL
  linarith only [h]

theorem full10_basic :
    0.363 ≤ millsV 0 ∧ 0.636 ≤ 1-millsV 0 ∧ 0.48 ≤ millsV (1/2) ∧ 0.629 ≤ millsV 1 ∧
    0.227 ≤ millsV (-0.5) ∧ 0.686 ≤ 1-millsV (-0.5) ∧ gaussianOmega (-0.5) ≤ 1.164 ∧
    1.1158 ≤ gaussianOmega (-0.5) := by
  have h0 : 0.7978 ≤ gaussianOmega 0 := by linarith only [strong_omega_zero.1]
  have h1 : gaussianOmega 0 ≤ 0.7979 := by linarith only [moment_short_zero]
  have h2 : 0.636 ≤ 1-millsV 0 := by
    unfold millsV millsL
    linarith only [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 0.7978) h0 2]
  have h3 : gaussianOmega (-0.5) ≤ 1.164 := by
    have hi := near_omega_inc (show (0:ℝ) ≤ 0.5 by norm_num)
      (show (-1:ℝ) ≤ -0.5 by norm_num)
    dsimp only at hi
    rw [show (-1:ℝ)+0.5 = -0.5 by norm_num,neg_add_cancel] at hi
    linarith only [hi,moment_short_minus_one,h1]
  have h4 : 1.1158 ≤ gaussianOmega (-0.5) := by
    have hh := (full10_mills_tangent (z := 0) (show (0:ℝ) ≤ 0.5 by norm_num)).2
    rw [zero_sub] at hh
    linarith only [hh,h0,h2]
  refine ⟨?_,h2,?_,?_,?_,?_,h3,h4⟩
  · unfold millsV millsL
    linarith only [pow_le_pow_left₀ (gaussianOmega_pos _).le h1 2]
  · unfold millsV millsL
    linarith only [moment_short_half,pow_le_pow_left₀ (gaussianOmega_pos _).le moment_short_half.le 2]
  · unfold millsV millsL
    linarith only [moment_short_one,pow_le_pow_left₀ (gaussianOmega_pos _).le moment_short_one.le 2]
  · have hi : millsL (-0.5) ≤ 0.664 := by unfold millsL; linarith only [h3]
    unfold millsV
    linarith only [mul_le_mul hi h3 (gaussianOmega_pos _).le (by norm_num)]
  have hi : 0.6158 ≤ millsL (-0.5) := by unfold millsL; linarith only [h4]
  unfold millsV
  linarith only [mul_le_mul hi h4 (by norm_num) (millsL_pos _).le]

variable {n : ℕ} {p v : Fin n → ℝ} {α h : ℝ}

set_option maxHeartbeats 1200000 in
theorem PriceSolution.full10_anchor11 (hs : PriceSolution α h p v)
    (hr : α-1 ≤ 1/11) {t : ℝ} (ht : 0 ≤ t)
    (he : deriv (gaussianM p v) t ≤ (α-1)*(gaussianM p v t)^2) :
    1/5.1 ≤ deriv (gaussianM p v) t ∧ 1.46 < gaussianM p v t := by
  obtain ⟨_,_,_,hv⟩ := hs.price
  obtain ⟨s,hy,_,hm,hd⟩ := near_match_one hs.law (fun i hi => (hv i hi).1) hs.top t
  obtain ⟨z,hz,hz'⟩ := near_mode (ht.trans hy)
  have hu := hd.trans (he.trans (mul_le_mul_of_nonneg_right hr (sq_nonneg (gaussianM p v t))))
  have hf : deriv (gaussianM (nearUniform 1) 0) s -
      (gaussianM (nearUniform 1) 0 s - millsL z)^2 ≤ (millsL z)^2/10 := by
    rw [hm]
    linarith only [hu,sq_nonneg (10*gaussianM p v t-11*millsL z)]
  have hp := millsL_pos z
  have h0 := short9_stein (fun r => near_stein_point s z r hz hz')
  have hL : 1 ≤ millsL z := by
    by_contra! h
    linarith only [h0,hf,pow_lt_pow_left₀ h hp.le (by decide : (2:ℕ) ≠ 0)]
  obtain ⟨hV,hW,hV5,hV1,hVa,hWa,hO,hO'⟩ := full10_basic
  have hO0 : 0.7978 ≤ gaussianOmega 0 := by linarith only [strong_omega_zero.1]
  have h1a := hV.trans (full10_mono.monotone hz.1)
  have h1b := hW.trans (sub_le_sub_left (full10_mono.monotone (sub_nonpos.mpr hz.2)) 1)
  have h1d : 1.5*0.438 ≤ gaussianOmega (z-s)-gaussianOmega (z-s+1.5) := by
    have hi := near_omega_inc (show (0:ℝ) ≤ 1.5 by norm_num) (sub_nonpos.mpr hz.2)
    dsimp only at hi
    rw [zero_add] at hi
    have hh : gaussianOmega 1.5 < 14/100 := by
      rw [show (1.5:ℝ) = 3/2 by norm_num]
      exact moment_short_three_halves
    linarith only [hi,hO0,hh]
  have h1c : 1.5*0.226 ≤ millsL z-millsL (z-1.5) := by
    have hr : 0.2 ≤ z := by
      unfold millsL at hL
      linarith only [hL,gaussianOmega_strictAnti.antitone hz.1,moment_short_zero]
    apply le_trans _ (full10_left hr)
    have h := (full10_mills_tangent (z := 0) (show (0:ℝ) ≤ 0.2 by norm_num)).1
    rw [zero_add] at h
    have hi := millsL_strict.monotone (show (0.2:ℝ)-1.5 ≤ -1 by norm_num)
    unfold millsL at h hi ⊢
    linarith only [h,hV,hO0,hi,moment_short_minus_one]
  have h1 := short9_stein (full10_split (C := 8.4)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) h1a h1b h1c h1d hz')
  have hL1 : 1.09 ≤ millsL z := by
    by_contra! h
    linarith only [h1,hf,pow_le_pow_left₀ hp.le h.le 2]
  have hZ : 1/2 ≤ z := by
    by_contra! h
    have hi := millsL_strict h
    unfold millsL at hi hL1
    linarith only [hi,hL1,moment_short_half]
  have h2a := hV5.trans (full10_mono.monotone hZ)
  have h5 : 0.9793 ≤ millsL (1/2) := by
    have h := (full10_mills_tangent (z := 0) (show (0:ℝ) ≤ 1/2 by norm_num)).1
    rw [zero_add] at h
    unfold millsL at h ⊢
    linarith only [h,hV,hO0]
  have h2c : 1.5*0.299 ≤ millsL z-millsL (z-1.5) := by
    apply le_trans _ (full10_left hZ)
    rw [show (1:ℝ)/2-1.5 = -1 by norm_num]
    unfold millsL at h5 ⊢
    linarith only [h5,moment_short_minus_one]
  have h2 := short9_stein (full10_split (C := 6.7)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) h2a h1b h2c h1d hz')
  have hL2 : 1.22 ≤ millsL z := by
    by_contra! h
    linarith only [h2,hf,pow_le_pow_left₀ hp.le h.le 2]
  have hW' : z-s ≤ -0.5 := by
    by_contra! h
    linarith only [gaussianOmega_strictAnti h,hL2,hz',hO]
  have h3b := hWa.trans (sub_le_sub_left (full10_mono.monotone hW') 1)
  have h3d : 1.5*0.55 ≤ gaussianOmega (z-s)-gaussianOmega (z-s+1.5) := by
    have hi := near_omega_inc (show (0:ℝ) ≤ 1.5 by norm_num) hW'
    dsimp only at hi
    rw [show (-0.5:ℝ)+1.5 = 1 by norm_num] at hi
    linarith only [hi,hO',moment_short_one]
  have h11 : 1.2193 ≤ millsL 1 := by
    have h := (full10_mills_tangent (z := 1/2) (show (0:ℝ) ≤ 1/2 by norm_num)).1
    rw [show (1:ℝ)/2+1/2 = 1 by norm_num] at h
    linarith only [h,hV5,h5]
  have h3c : 1.5*0.37 ≤ millsL z-millsL (z-1.5) := by
    have hh : millsL (-0.5) ≤ 0.664 := by unfold millsL; linarith only [hO]
    rcases le_total z 1 with h|h
    · have hi := millsL_strict.monotone (show z-1.5 ≤ -0.5 by linarith only [h])
      linarith only [hi,hL2,hh]
    apply le_trans _ (full10_left h)
    rw [show (1:ℝ)-1.5 = -0.5 by norm_num]
    linarith only [h11,hh]
  have h3 := short9_stein (full10_split (C := 5.5)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) h2a h3b h3c h3d hz')
  have hL3 : 1.348 ≤ millsL z := by
    by_contra! h
    linarith only [h3,hf,pow_le_pow_left₀ hp.le h.le 2]
  have h4c : 1.5*0.41 ≤ millsL z-millsL (z-1.5) := by
    have hh : millsL (-0.3) ≤ 0.73 := by
      have hu := (full10_mills_tangent (z := -0.3) (show (0:ℝ) ≤ 0.3 by norm_num)).1
      rw [neg_add_cancel] at hu
      have ha := hVa.trans (full10_mono.monotone (show (-0.5:ℝ) ≤ -0.3 by norm_num))
      unfold millsL at hu ⊢
      linarith only [hu,ha,moment_short_zero]
    rcases le_total z 1.2 with h|h
    · have hi := millsL_strict.monotone (show z-1.5 ≤ -0.3 by linarith only [h])
      linarith only [hi,hL3,hh]
    apply le_trans _ (full10_left h)
    have hu := (full10_mills_tangent (z := 1) (show (0:ℝ) ≤ 0.2 by norm_num)).1
    rw [show (1:ℝ)+0.2 = 1.2 by norm_num] at hu
    rw [show (1.2:ℝ)-1.5 = -0.3 by norm_num]
    linarith only [h11,hh,hu,hV1]
  have h4a : 0.629 ≤ millsV z := by
    apply le_trans hV1
    apply full10_mono.monotone
    by_contra! h
    have hi := millsL_strict h
    unfold millsL at hi hL3
    linarith only [hi,hL3,moment_short_one]
  have h4 := short9_stein (full10_split (C := 5.1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) h4a h3b h4c h3d hz')
  rw [hm] at h4
  have hh : 1/5.1 ≤ deriv (gaussianM p v) t := by
    linarith only [h4,hd,sq_nonneg (gaussianM p v t-millsL z)]
  refine ⟨hh,?_⟩
  have hm' := gaussianM_pos hs.law v t
  by_contra! h
  linarith only [hh,he,mul_le_mul_of_nonneg_right hr (sq_nonneg (gaussianM p v t)),
    pow_le_pow_left₀ hm'.le h 2]

end Selection
