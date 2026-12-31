import Inter11Curve15
import Inter11Hazard
import Inter11Credit

noncomputable section
open Real Set Profiles
namespace Selection

variable {m r x : ℝ}

set_option maxHeartbeats 1100000 in
theorem inter11_negative_small (hm : 2 ≤ m) (hu : m ≤ 2.55) (hx : m ≤ x)
    (hw : m*x ≤ 9.14) (hr : 1 ≤ r) (he : r*gaussianOmega (m-x) = m) :
    m^2/2+m*hazardScale (m-x)-(log r-log (1+r)/2) ≤ inter11Curve (m*x) := by
  have hp : 0 < m := by linarith only [hm]
  have hc := inter11_credit15 hx hm hr he
  rcases le_total x (m+0.5) with h|h
  · have hz := hazardScale_bound (m-x)
    rw [neg_sub,max_eq_left (sub_nonneg.mpr hx)] at hz
    have hh := inter11_curve_span (c := 0.875*m-0.28) (d := 0.58)
      hp (by norm_num) (by norm_num : (0:ℝ) < 0.5)
      (sub_nonneg.mpr hx) (by linarith only [h]) le_rfl
      (by linarith only [inter11_curve0 hm hu]) (by linarith only [inter11_curve1 hm hu])
    rw [show m+(x-m)=x by ring] at hh
    linarith only [hh,hc,mul_le_mul_of_nonneg_left hz hp.le]
  have hz := mul_le_mul_of_nonneg_left (inter11_hazard_far h) hp.le
  rcases le_total x (m+1) with h'|h'
  · have hh := inter11_curve_span (c := 0.8*m-0.28) (d := 0.58)
      hp (by norm_num) (by norm_num : (0.5:ℝ) < 1)
      (show 0.5 ≤ x-m by linarith only [h]) (by linarith only [h']) (by norm_num)
      (by linarith only [inter11_curve1 hm hu,hm]) (by linarith only [inter11_curve2 hm hu])
    rw [show m+(x-m)=x by ring] at hh
    linarith only [hh,hc,hz]
  have hh := inter11_curve_interval (by positivity) (mul_le_mul_of_nonneg_left h' hp.le) hw
    (by linarith only [hu] : 0.8*m+0.35 ≤ 2.435) (inter11_curve2 hm hu)
  linarith only [hh,hz,inter11_credit_weak hr]

set_option maxHeartbeats 1100000 in
theorem inter11_negative_large (hm : 2.55 ≤ m) (hx : m ≤ x)
    (hw : m*x ≤ 9.14) (hr : 1 ≤ r) (he : r*gaussianOmega (m-x) = m) :
    m^2/2+m*hazardScale (m-x)-(log r-log (1+r)/2) ≤ inter11Curve (m*x) := by
  have hp : 0 < m := by linarith only [hm]
  have hx0 := hp.trans_le hx
  have hz := hazardScale_bound (m-x)
  rw [neg_sub,max_eq_left (sub_nonneg.mpr hx)] at hz
  have h4 := mul_le_mul_of_nonneg_left hz hp.le
  rcases le_total x (m+0.32) with h|h
  · have ht : x-m+0.8 ≤ 1.12 := by linarith only [h]
    have hs : 2.275 ≤ r := by linarith only [inter11_credit_shift hx hr he hm ht]
    have hh := inter11_credit_lower hr (show (0:ℝ) < 0.57 by norm_num)
      (by linarith only [hs,sq_nonneg (r-2.275)])
    have h1 : m*(m+0) ≤ m*x := by linarith only [mul_le_mul_of_nonneg_left hx hp.le]
    have hu : m ≤ 3.03 := by linarith only [h1,hw,sq_nonneg (m-3.03)]
    have hc := inter11_curve_interval (by positivity) h1 hw
      (by linarith only [hu] : 0.875*m+(-0.22) ≤ 2.435) (inter11_curve3 hm hu)
    linarith only [hc,h4,hh]
  rcases le_total x (m+0.5) with h'|h'
  · have ht : x-m+0.8 ≤ 1.3 := by linarith only [h']
    have hs : 1.96 ≤ r := by linarith only [inter11_credit_shift hx hr he hm ht]
    have hh := inter11_credit_lower hr (show (0:ℝ) < 0.29 by norm_num)
      (by linarith only [hs,sq_nonneg (r-1.96)])
    have h1 := mul_le_mul_of_nonneg_left h hp.le
    have hu : m ≤ 2.88 := by linarith only [h1,hw,sq_nonneg (m-2.88)]
    have hc := inter11_curve_interval (by positivity) h1 hw
      (by linarith only [hu] : 0.875*m+(-0.125) ≤ 2.435) (inter11_curve4 hm hu)
    linarith only [hc,h4,hh]
  have ht : x-m+0.8 ≤ 1.84 := by
    linarith only [mul_le_mul_of_nonneg_right hm hx0.le,hw,hm]
  have hs : 1.38 ≤ r := by linarith only [inter11_credit_shift hx hr he hm ht]
  have hh := inter11_credit_small hr (show (0:ℝ) < 0.26 by norm_num)
    (by linarith only [hs,sq_nonneg (r-1.38)])
  have h1 := mul_le_mul_of_nonneg_left h' hp.le
  have hu : m ≤ 2.79 := by linarith only [h1,hw,sq_nonneg (m-2.79)]
  have hc := inter11_curve_interval (by positivity) h1 hw
    (by linarith only [hu] : 0.875*m+(-0.06) ≤ 2.435) (inter11_curve5 hm hu)
  linarith only [hc,hh,hm,mul_le_mul_of_nonneg_left (inter11_hazard_far h') hp.le]

end Selection
