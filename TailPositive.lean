import TailPositiveCap

noncomputable section
open Real Set
namespace Selection

theorem tail_log_omega {y : ℝ} (hu : y ≤ 5/4) :
    log (gaussianOmega y) ≤ log (gaussianOmega (5/4)) + 1.5*(5/4-y) := by
  rcases hu.eq_or_lt with h|h
  · rw [h]
    linarith
  obtain ⟨z,hz,he⟩ := exists_hasDerivAt_eq_slope (fun t => log (gaussianOmega t))
    (fun t => -millsL t) h
    (fun t _ => (gaussianOmega_log_deriv t).continuousAt.continuousWithinAt)
    (fun t _ => gaussianOmega_log_deriv t)
  have ht : millsL z ≤ 1.5 := by
    refine (millsL_strict hz.2).le.trans ?_
    unfold millsL
    linarith [positive_end.1]
  have hh := (le_div_iff₀ (sub_pos.mpr h)).mp
    ((neg_le_neg ht).trans_eq he)
  linarith

theorem tail_price_credit {y m r : ℝ} (hm : 5 ≤ m) (hr : 1 ≤ r)
    (hy : 0 ≤ y) (hu : y ≤ 5/4) (he : r*gaussianOmega y=m) :
    1.5 - 0.75*(5/4-y) ≤ log r - log (1+r)/2 := by
  have hp : 0 < r := by linarith
  have h1 : 24*gaussianOmega (5/4) ≤ r*gaussianOmega y := by linarith [positive_end.1]
  have h2 := log_le_log (mul_pos (by norm_num) (gaussianOmega_pos _)) h1
  rw [log_mul (by norm_num) (gaussianOmega_pos _).ne',
    log_mul hp.ne' (gaussianOmega_pos _).ne'] at h2
  have h3 : 3.16 < log 24 := log_floor_cert (by norm_num) 2 9 (by decide) (by norm_num)
  have h4 : gaussianOmega y ≤ 0.8 := by
    linarith [gaussianOmega_strictAnti.antitone hy,strong_omega_zero.2]
  have h5 : (1+r)/r ≤ 1.16 := by
    rw [div_le_iff₀ hp]
    linarith [mul_le_mul_of_nonneg_left h4 hp.le]
  have h6 := log_le_sub_one_of_pos (show 0 < (1+r)/r by positivity)
  rw [log_div (by positivity) hp.ne'] at h6
  linarith only [h2,h3,h5,h6,tail_log_omega hu]

theorem tail_log_floor {m x : ℝ} (hm : 5 ≤ m)
    (hl : 0 ≤ m-x) (hu : m-x ≤ 5/4) :
    0.559*m^2 + m*(5/4-(m-x))/2 < m^2*log (1+x/m) := by
  have mp : 0 < m := by linarith
  have hp : 0 < 1+x/m := by
    have : 0 < x := by linarith
    positivity
  have h₁ : 0.559 < log (7/4) := log_floor_cert (by norm_num) 5 4 (by decide) (by norm_num)
  have h₂ := log_le_sub_one_of_pos (show 0 < (7/4)/(1+x/m) by positivity)
  rw [log_div (by norm_num) hp.ne'] at h₂
  have h₃ : (7/4)/(1+x/m) ≤ 1 - (5/4-(m-x))/(2*m) := by
    rw [div_le_iff₀ hp]
    field_simp
    rw [le_div_iff₀ (by positivity)]
    linarith only [mul_nonneg (sub_nonneg.mpr hu) hl,
      mul_nonneg (sub_nonneg.mpr hm) mp.le]
  have ht := mul_lt_mul_of_pos_left
    (show 0.559+(5/4-(m-x))/(2*m) < log (1+x/m) by linarith only [h₁,h₂,h₃])
    (pow_pos mp 2)
  rw [mul_add,show m^2*((5/4-(m-x))/(2*m)) = m*(5/4-(m-x))/2 by field_simp;ring] at ht
  linarith only [ht]

theorem tail_positive {m x r : ℝ} (hm : 5 ≤ m) (hl : 0 ≤ m-x) (hu : m-x ≤ 5/4)
    (hr : 1 ≤ r) (he : r*gaussianOmega (m-x)=m) :
    m^2/2 + m*hazardScale (m-x) - (log r - log (1+r)/2) < m^2*log (1+x/m) := by
  have ht := mul_le_mul_of_nonneg_left (positive_scale hl hu) (by linarith : 0 ≤ m)
  have hw : 0 < 0.059*m^2-0.56*m+1.5 := by
    linarith only [hm,sq_nonneg (m-5)]
  linarith only [ht,hw,tail_price_credit hm hr hl hu he,tail_log_floor hm hl hu,
    mul_nonneg (show 0 ≤ 0.19*m-0.75 by linarith) (sub_nonneg.mpr hu)]

end Selection
