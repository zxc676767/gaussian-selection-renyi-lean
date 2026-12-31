import Inter11Credit
import Inter11Mid

noncomputable section
open Real Set Profiles
namespace Selection

set_option maxHeartbeats 1200000
variable {m r x : ℝ}

theorem inter11_mid_negative (hm : 2.24 ≤ m) (hx : m ≤ x)
    (hw : m*x ≤ 12.73) (hr : 1 ≤ r) (he : r*gaussianOmega (m-x) = m) :
    m^2/2+m*hazardScale (m-x)-(log r-log (1+r)/2) ≤ inter11Mid (m*x) := by
  have hp : 0 < m := by linarith only [hm]
  have hx0 := hp.trans_le hx
  have h1 : m*(m+0) ≤ m*x := by linarith only [mul_le_mul_of_nonneg_left hx hp.le]
  have h3 := hazardScale_bound (m-x)
  rw [neg_sub,max_eq_left (sub_nonneg.mpr hx)] at h3
  have h4 := mul_le_mul_of_nonneg_left h3 hp.le
  have hu : m ≤ 3.57 := by linarith only [h1,hw,sq_nonneg (m-3.57)]
  by_cases hs : 1.94 ≤ r
  · have hh := inter11_credit_lower hr (show (0:ℝ) < 0.25 by norm_num)
      (by linarith only [hs,sq_nonneg (r-1.94)])
    have hc := inter11_mid_interval (by positivity) h1 hw
      (by linarith only [hu] : 0.875*m+(-0.1) ≤ 3.03) (inter11_mid_first hm hu)
    linarith only [hc,h4,hh]
  have h35 : m+0.35 ≤ x := by
    by_contra! hh
    have ht : x-m+0.8 ≤ 1.15 := by linarith only [hh]
    linarith only [inter11_credit_shift hx hr he hm ht,lt_of_not_ge hs]
  have h32 : m ≤ 3.2 := by
    by_contra! hh
    have hl : x ≤ m+0.8 := by linarith only [mul_le_mul_of_nonneg_right hh.le hx0.le,hw,hh]
    have ht : x-m+0.8 ≤ 1.6 := by linarith only [hl]
    linarith only [inter11_credit_shift hx hr he hh.le ht,lt_of_not_ge hs]
  rcases le_total x (m+0.8) with h|h
  · have ht : x-m+0.8 ≤ 1.6 := by linarith only [h]
    have hs' : 1.4 ≤ r := by linarith only [inter11_credit_shift hx hr he hm ht]
    have hh := inter11_credit_small hr (show (0:ℝ) < 0.24 by norm_num)
      (by linarith only [hs',sq_nonneg (r-1.4)])
    have hc := inter11_mid_interval (by positivity) (mul_le_mul_of_nonneg_left h35 hp.le) hw
      (by linarith only [h32] : 0.875*m+0.12 ≤ 3.03) (inter11_mid_second hm h32)
    linarith only [hc,h4,hh]
  rcases le_total m 2.9 with h29|h29
  · have hc := inter11_mid_interval (by positivity) (mul_le_mul_of_nonneg_left h hp.le) hw
      (by linarith only [h29] : 0.875*m+0.35 ≤ 3.03) (inter11_mid_third hm h29)
    linarith only [hc,h4,inter11_credit_weak hr]
  have ht : x-m+0.8 ≤ 2.29 := by
    linarith only [mul_le_mul_of_nonneg_right h29 hx0.le,hw,h29]
  have hs' : 1.26 ≤ r := by linarith only [inter11_credit_shift hx hr he h29 ht]
  have hh := inter11_credit_small hr (show (0:ℝ) < 0.44 by norm_num)
    (by linarith only [hs',sq_nonneg (r-1.26)])
  have hc := inter11_mid_interval (by positivity) (mul_le_mul_of_nonneg_left h hp.le) hw
    (by linarith only [h32] : 0.875*m+0.22 ≤ 3.03) (inter11_mid_fourth h29 h32)
  linarith only [hc,h4,hh]

end Selection
