import Full10Closed

noncomputable section
open Real Set Profiles
namespace Selection

open ProbabilityTheory

theorem inter11_hazard_half : hazardScale (-0.5) ≤ 1.05 := by
  have ht : 0.351 ≤ gaussianPDFReal 0 1 (-0.5) := by
    rw [strong_pdf_id]
    have hh := strong_exp_cubic (show (0:ℝ) ≤ 0.125 by norm_num)
    have hu : 0.882 ≤ exp (-( (-0.5:ℝ)^2 )/2) := by
      rw [show -( (-0.5:ℝ)^2 )/2 = -0.125 by norm_num]
      linarith only [hh]
    linarith only [mul_le_mul strong_omega_zero.1.le hu (by norm_num)
      (half_pos (gaussianOmega_pos 0)).le]
  have hh := gaussianPhi_pos (-0.5)
  have h1 := log_le_sub_one_of_pos (show 0 < 1/(exp 1*gaussianPhi (-0.5)) by positivity)
  rw [log_div one_ne_zero (by positivity),log_mul (exp_pos _).ne' hh.ne',log_one,log_exp] at h1
  have h2 := mul_le_mul_of_nonneg_right h1 hh.le
  have he : 1/(exp 1*gaussianPhi (-0.5))*gaussianPhi (-0.5) = 1/exp 1 := by
    field_simp
    ring
  rw [sub_mul (1/(exp 1*gaussianPhi (-0.5))),he] at h2
  have h3 : 1/exp 1 ≤ 0.368 := by
    rw [div_le_iff₀ (exp_pos _)]
    linarith only [exp_one_gt_d9]
  rw [hazardScale,normalLoss,gaussianOmega,div_div_eq_mul_div,
    div_le_iff₀ (show 0 < gaussianPDFReal 0 1 (-0.5) by linarith only [ht])]
  linarith only [ht,h2,h3]

theorem inter11_hazard_far {m x : ℝ} (h : m+0.5 ≤ x) :
    hazardScale (m-x) ≤ 0.8+(x-m)/2 := by
  have hh := hazardScale_rise.monotone (show m-x ≤ -0.5 by linarith only [h])
  linarith only [hh,inter11_hazard_half]

theorem inter11_hazard_log {u : ℝ} (hu : u ≤ 0) :
    log (gaussianOmega u) ≤ log (gaussianOmega 0)-0.8*u := by
  rcases hu.eq_or_lt with h|h
  · rw [h];linarith
  obtain ⟨z,hz,he⟩ := exists_hasDerivAt_eq_slope (fun t => log (gaussianOmega t))
    (fun t => -millsL t) h
    (fun t _ => (gaussianOmega_log_deriv t).continuousAt.continuousWithinAt)
    (fun t _ => gaussianOmega_log_deriv t)
  have ht : millsL z ≤ 0.8 := by
    refine (millsL_strict hz.2).le.trans ?_
    unfold millsL
    linarith only [strong_omega_zero.2]
  have hh := (le_div_iff₀ (sub_pos.mpr h)).mp ((neg_le_neg ht).trans_eq he)
  linarith only [hh]

theorem inter11_credit15 {x m r : ℝ} (hx : m ≤ x) (hm : 2 ≤ m)
    (hr : 1 ≤ r) (he : r*gaussianOmega (m-x) = m) :
    0.28-0.58*(x-m) ≤ log r-log (1+r)/2 := by
  let u := m-x
  let W := gaussianOmega u
  have hp := zero_lt_one.trans_le hr
  have hw : 0 < W := gaussianOmega_pos _
  have hu : u ≤ 0 := sub_nonpos.mpr hx
  have hi : 0.79 ≤ gaussianOmega 0 := by linarith only [strong_omega_zero.1]
  have h2 : 2 ≤ r*W := hm.trans_eq he.symm
  have hh : 4*(1+r) ≤ r*r*(W*(2+W)) := by
    have hb := mul_nonneg (sub_nonneg.mpr h2) (show 0 ≤ 2*r+2+r*W by positivity)
    linarith only [hb]
  have hlg := log_le_log (by positivity : 0 < 4*(1+r)) hh
  rw [log_mul (by norm_num) (by positivity),log_mul (by positivity) (by positivity),
    log_mul hp.ne' hp.ne',log_mul hw.ne' (by positivity)] at hlg
  have hW : W ≤ gaussianOmega 0+(x-m) := by
    have hh' := millsL_strict.monotone hu
    unfold millsL u at hh'
    unfold W u
    linarith only [hh']
  have hv := log_le_sub_one_of_pos (show 0 < (2+W)/(2+gaussianOmega 0) by positivity)
  rw [log_div (by positivity) (by positivity)] at hv
  have h3 : log (2+W)-log (2+gaussianOmega 0) ≤ 0.36*(x-m) := by
    refine hv.trans ?_
    rw [sub_le_iff_le_add,div_le_iff₀ (by positivity)]
    linarith only [hW,hx,mul_le_mul_of_nonneg_right hi (sub_nonneg.mpr hx)]
  have h4 : 0.56 ≤ log 4-log (gaussianOmega 0)-log (2+gaussianOmega 0) := by
    rw [← log_div (by norm_num) (gaussianOmega_pos _).ne',← log_div
      (by positivity) (by positivity)]
    have hl : 1+0.78 ≤ 4/gaussianOmega 0/(2+gaussianOmega 0) := by
      rw [le_div_iff₀ (by positivity),le_div_iff₀ (gaussianOmega_pos _)]
      have ho : gaussianOmega 0 ≤ 0.8 := by linarith only [strong_omega_zero.2]
      linarith only [ho,pow_le_pow_left₀ (gaussianOmega_pos _).le ho 2]
    exact (show (0.56:ℝ) ≤ 2*0.78/(2+0.78) by norm_num).trans
      ((localCut_log (by norm_num)).le.trans (log_le_log (by norm_num) hl))
  have hu' : log W ≤ log (gaussianOmega 0)-0.8*(m-x) := inter11_hazard_log hu
  linarith only [hu',hlg,h3,h4]

end Selection
