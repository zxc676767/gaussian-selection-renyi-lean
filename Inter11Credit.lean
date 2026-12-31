import Full10Closed

noncomputable section
open Real Set Profiles
namespace Selection

variable {m r x δ : ℝ}

theorem inter11_credit_lower (hr : 1 ≤ r) (hδ : 0 < δ)
    (h : (1+δ)*(1+r) ≤ r*r) : δ/(2+δ) ≤ log r-log (1+r)/2 := by
  have hp := zero_lt_one.trans_le hr
  have hh := log_le_log (by positivity : 0 < (1+δ)*(1+r)) h
  rw [log_mul (by positivity) (by positivity), log_mul hp.ne' hp.ne'] at hh
  have hb := localCut_log hδ
  rw [mul_div_assoc] at hb
  linarith only [hh,hb]

theorem inter11_credit_small (hr : 1 ≤ r) (hδ : 0 < δ)
    (h : 1+r ≤ (1+δ)*(r*r)) : -(δ/2) ≤ log r-log (1+r)/2 := by
  have hp := zero_lt_one.trans_le hr
  have hh := log_le_log (by positivity : 0 < 1+r) h
  rw [log_mul (by positivity) (by positivity), log_mul hp.ne' hp.ne'] at hh
  linarith only [hh,log_le_sub_one_of_pos (by positivity : 0 < 1+δ)]

theorem inter11_credit_weak (hr : 1 ≤ r) :
    -0.35 ≤ log r-log (1+r)/2 := by
  have hp := zero_lt_one.trans_le hr
  have hh := log_le_log (by positivity : 0 < 1+r) (show 1+r ≤ 2*r by linarith)
  rw [log_mul (by norm_num) hp.ne'] at hh
  linarith only [hh,log_two_lt_d9,log_nonneg hr]

theorem inter11_credit_shift (hx : m ≤ x) (hr : 1 ≤ r) (he : r*gaussianOmega (m-x) = m)
    {u v : ℝ} (hm : u ≤ m) (hd : x-m+0.8 ≤ v) :
    u ≤ r*v := by
  have hh := millsL_strict.monotone (sub_nonpos.mpr hx)
  unfold millsL at hh
  have h : gaussianOmega (m-x) ≤ v := by linarith only [hh,hd,strong_omega_zero.2]
  linarith only [he,hm,mul_le_mul_of_nonneg_left h (zero_le_one.trans hr)]

theorem inter11_credit_large (hm : 4.1 ≤ m) (hx : m ≤ x)
    (hw : m*x ≤ 24.35) (hr : 1 ≤ r) (he : r*gaussianOmega (m-x) = m) :
    0.875*m-(log r-log (1+r)/2) ≤ 3.97 := by
  have hp : 0 < m := by linarith only [hm]
  have hx0 := hp.trans_le hx
  rcases le_total m 4.4 with h|h
  · have hs : 1.55 ≤ r := by
      have ht : x-m+0.8 ≤ 2.64 := by
        linarith only [mul_le_mul_of_nonneg_right hm hx0.le,hw,hm]
      linarith only [inter11_credit_shift hx hr he hm ht]
    have hh := inter11_credit_small hr (show (0:ℝ) < 0.2 by norm_num)
      (by linarith only [hs,sq_nonneg (r-1.55)])
    linarith only [h,hh]
  rcases le_total m 4.61 with hu|hu
  · have hs : 2.25 ≤ r := by
      have ht : x-m+0.8 ≤ 1.94 := by
        linarith only [mul_le_mul_of_nonneg_right h hx0.le,hw,h]
      linarith only [inter11_credit_shift hx hr he h ht]
    have hh := inter11_credit_lower hr (show (0:ℝ) < 0.5 by norm_num)
      (by linarith only [hs,sq_nonneg (r-2.25)])
    linarith only [hu,hh]
  have hs : 3 ≤ r := by
    have ht : x-m+0.8 ≤ 1.48 := by
      linarith only [mul_le_mul_of_nonneg_right hu hx0.le,hw,hu]
    linarith only [inter11_credit_shift hx hr he hu ht]
  have hh := inter11_credit_lower hr (show (0:ℝ) < 1.2 by norm_num)
    (by linarith only [hs,sq_nonneg (r-3)])
  have hh' : m ≤ 4.94 := by
    linarith only [mul_le_mul_of_nonneg_left hx hp.le,hw,sq_nonneg (m-4.94)]
  linarith only [hh',hh]

end Selection
