import Full10Closed

noncomputable section
open Real Set Profiles
namespace Selection

variable {n : ℕ} {p v : Fin n → ℝ} {α h x m r y : ℝ}

theorem inter11_chords {z w : ℝ} (hz : 1.5 ≤ millsL z) (he : millsL z = gaussianOmega w) :
    1.5*0.466 ≤ millsL z-millsL (z-1.5) ∧
    1.5*0.466 ≤ gaussianOmega w-gaussianOmega (w+1.5) := by
  constructor
  · rcases le_total z 1.5 with h|h
    · have hm := millsL_strict.monotone (sub_nonpos.mpr h)
      change millsL (z-1.5) ≤ 0 + gaussianOmega 0 at hm
      linarith only [hz,hm,strong_omega_zero.2]
    have hm := gaussianOmega_strictAnti.antitone (sub_nonneg.mpr h)
    unfold millsL
    linarith only [hm,gaussianOmega_pos z,strong_omega_zero.2]
  rcases le_total 0 (w+1.5) with h|h
  · linarith only [hz,he,gaussianOmega_strictAnti.antitone h,strong_omega_zero.2]
  have hm := millsL_strict.monotone h
  have hp := millsL_pos w
  unfold millsL at hm hp
  linarith only [hm,hp,strong_omega_zero.2]

theorem PriceSolution.inter11_boost (hs : PriceSolution α h p v)
    (hr : α-1 ≤ 1/28) {t : ℝ} (ht : 0 ≤ t)
    (he : deriv (gaussianM p v) t ≤ (α-1)*(gaussianM p v t)^2) :
    2.64 < gaussianM p v t := by
  obtain ⟨_,_,_,hv⟩ := hs.price
  obtain ⟨s,hy,_,hm,hd⟩ := near_match_one hs.law (fun i hi => (hv i hi).1) hs.top t
  obtain ⟨z,hz,hz'⟩ := near_mode (ht.trans hy)
  have hu := hd.trans (he.trans (mul_le_mul_of_nonneg_right hr (sq_nonneg (gaussianM p v t))))
  have hf : deriv (gaussianM (nearUniform 1) 0) s -
      (gaussianM (nearUniform 1) 0 s - millsL z)^2 ≤ (millsL z)^2/27 := by
    rw [hm]
    linarith only [hu,sq_nonneg (27*gaussianM p v t-28*millsL z)]
  have hp := millsL_pos z
  have h0 := short9_stein (fun r => near_stein_point s z r hz hz')
  have hl1 : 1.5 ≤ millsL z := by
    by_contra! h
    linarith only [h0,hf,pow_le_pow_left₀ hp.le h.le 2]
  have h1 := short9_stein (fun r => gap9_stein_point (c := 0.466) (d := 0.466)
    (C := 5.85) (K := 1.5) (by norm_num) (by norm_num) (by norm_num)
    (fun {_ _} h he => inter11_chords h he) s z r hl1 hz')
  have hl2 : 2.14 ≤ millsL z := by
    by_contra! h
    linarith only [h1,hf,pow_le_pow_left₀ hp.le h.le 2]
  have h2 := short9_stein (fun r => gap8_stein_point s z r hl2 hz')
  rw [hm] at h2
  have hm' := gaussianM_pos hs.law v t
  by_contra! h
  linarith only [h2,hu,sq_nonneg (gaussianM p v t-millsL z),pow_le_pow_left₀ hm'.le h 2]

theorem inter11_omega_log (hy : 0 ≤ y) :
    log (gaussianOmega y) ≤ log (gaussianOmega 0)-0.78*y := by
  rcases hy.eq_or_lt with h|h
  · rw [←h]
    linarith
  obtain ⟨z,hz,he⟩ := exists_hasDerivAt_eq_slope (fun t => log (gaussianOmega t))
    (fun t => -millsL t) h
    (fun t _ => (gaussianOmega_log_deriv t).continuousAt.continuousWithinAt)
    (fun t _ => gaussianOmega_log_deriv t)
  have ht : 0.78 ≤ millsL z := by
    refine le_trans ?_ (millsL_strict hz.1).le
    unfold millsL
    linarith only [strong_omega_zero.1]
  have hh := (div_le_iff₀ (sub_pos.mpr h)).mp
    (he.symm.trans_le (neg_le_neg ht))
  linarith only [hh]

theorem inter11_credit_pos (hm : 2.64 ≤ m) (hr : 1 ≤ r) (hy : 0 ≤ y)
    (he : r*gaussianOmega y=m) :
    0.38+0.39*y ≤ log r-log (1+r)/2 := by
  have hp := zero_lt_one.trans_le hr
  have h1 : 3.3*gaussianOmega 0 ≤ r*gaussianOmega y := by linarith only [strong_omega_zero.2,hm,he]
  have h2 := log_le_log (mul_pos (by norm_num) (gaussianOmega_pos _)) h1
  rw [log_mul (by norm_num) (gaussianOmega_pos _).ne',
    log_mul hp.ne' (gaussianOmega_pos _).ne'] at h2
  have h3 : 1.069 < log 3.3 := by
    have hh := localCut_log (by norm_num : (0:ℝ)<2.3)
    rw [show (1:ℝ)+2.3 = 3.3 by norm_num] at hh
    linarith only [hh]
  have h4 : gaussianOmega y ≤ 0.8 := by
    linarith only [gaussianOmega_strictAnti.antitone hy,strong_omega_zero.2]
  have h5 : (1+r)/r ≤ 1.305 := by
    rw [div_le_iff₀ hp]
    linarith only [mul_le_mul_of_nonneg_left h4 hp.le,hm,he]
  have h6 := log_le_sub_one_of_pos (show 0 < (1+r)/r by positivity)
  rw [log_div (by positivity) hp.ne'] at h6
  linarith only [h2,h3,h5,h6,inter11_omega_log hy]

end Selection
