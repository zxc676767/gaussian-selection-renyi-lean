import Inter11Log14
import Inter11Neg15

noncomputable section
open Real Set Profiles
namespace Selection

variable {m r x a b w : ℝ}

theorem inter11_mid14_interval (ha : 0 < a) (h : a ≤ w) (hu : w ≤ 7.2)
    (hb : b ≤ 2.16) (hl : a/2+b ≤ inter11Curve14 a) :
    w/2+b ≤ inter11Curve14 w := by
  have hw := ha.trans_le h
  rcases h.eq_or_lt with he|he
  · rwa [←he]
  have hi : 7.2/2+b ≤ inter11Curve14 7.2 := by
    unfold inter11Curve14
    norm_num
    linarith only [hb]
  have hh : 0 < 7.2-a := sub_pos.mpr (he.trans_le hu)
  rw [inter11Curve14,le_div_iff₀ (by positivity)] at hl hi ⊢
  apply le_of_mul_le_mul_left _ hh
  linarith only [mul_le_mul_of_nonneg_left hl (sub_nonneg.mpr hu),
    mul_le_mul_of_nonneg_left hi (sub_nonneg.mpr h),
    mul_nonneg hh.le (mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hu))]

variable {y c d : ℝ}

theorem inter11_mid14_span (hm : 0 < m) (hd : 0 ≤ d) (h : a < b)
    (h1 : a ≤ y) (h2 : y ≤ b) (ha : 0 ≤ a)
    (hl : m*(m+a)/2+(c+d*a) ≤ inter11Curve14 (m*(m+a)))
    (hr : m*(m+b)/2+(c+d*b) ≤ inter11Curve14 (m*(m+b))) :
    m*(m+y)/2+(c+d*y) ≤ inter11Curve14 (m*(m+y)) := by
  have hy := ha.trans h1
  have hb := ha.trans h.le
  rw [inter11Curve14,le_div_iff₀ (by positivity)] at hl hr ⊢
  apply le_of_mul_le_mul_left _ (sub_pos.mpr h)
  have hh := mul_nonneg (sub_nonneg.mpr h.le) (mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr h2))
  linarith only [mul_le_mul_of_nonneg_left hl (sub_nonneg.mpr h2),
    mul_le_mul_of_nonneg_left hr (sub_nonneg.mpr h1),
    mul_nonneg (show 0 ≤ m*(m/2+d) by positivity) hh]

theorem inter11_mid140 (hm : 2 ≤ m) (hu : m ≤ 2.55) :
    m*(m+0)/2+(0.875*m+(-0.28)) ≤ inter11Curve14 (m*(m+0)) := by
  have hp : 0 < m := by linarith only [hm]
  have h := sub_nonneg.mpr hm
  have g := sub_nonneg.mpr hu
  rw [inter11Curve14,le_div_iff₀ (by positivity)]
  linarith only [pow_nonneg h 4, mul_nonneg (pow_nonneg h 3) g,
    mul_nonneg (sq_nonneg (m-2)) (sq_nonneg (2.55-m)), mul_nonneg h (pow_nonneg g 3),
    pow_nonneg g 4]

theorem inter11_mid141 (hm : 2 ≤ m) (hu : m ≤ 2.55) :
    m*(m+0.5)/2+(0.875*m+(0.01)) ≤ inter11Curve14 (m*(m+0.5)) := by
  have hp : 0 < m := by linarith only [hm]
  have h := sub_nonneg.mpr hm
  have g := sub_nonneg.mpr hu
  rw [inter11Curve14,le_div_iff₀ (by positivity)]
  linarith only [pow_nonneg h 4, mul_nonneg (pow_nonneg h 3) g,
    mul_nonneg (sq_nonneg (m-2)) (sq_nonneg (2.55-m)), mul_nonneg h (pow_nonneg g 3),
    pow_nonneg g 4]

theorem inter11_mid142 (hm : 2 ≤ m) (hu : m ≤ 2.45) :
    m*(m+1)/2+(0.8*m+(0.35)) ≤ inter11Curve14 (m*(m+1)) := by
  have hp : 0 < m := by linarith only [hm]
  have h := sub_nonneg.mpr hm
  have g := sub_nonneg.mpr hu
  rw [inter11Curve14,le_div_iff₀ (by positivity)]
  linarith only [pow_nonneg h 4, mul_nonneg (pow_nonneg h 3) g,
    mul_nonneg (sq_nonneg (m-2)) (sq_nonneg (2.45-m)), mul_nonneg h (pow_nonneg g 3),
    pow_nonneg g 4]

theorem inter11_mid143 (hm : 2.55 ≤ m) (hu : m ≤ 2.69) :
    m*(m+0)/2+(0.875*m+(-0.23)) ≤ inter11Curve14 (m*(m+0)) := by
  have hp : 0 < m := by linarith only [hm]
  have h := sub_nonneg.mpr hm
  have g := sub_nonneg.mpr hu
  rw [inter11Curve14,le_div_iff₀ (by positivity)]
  linarith only [pow_nonneg h 4, mul_nonneg (pow_nonneg h 3) g,
    mul_nonneg (sq_nonneg (m-2.55)) (sq_nonneg (2.69-m)), mul_nonneg h (pow_nonneg g 3),
    pow_nonneg g 4]

set_option maxHeartbeats 1100000 in
theorem inter11_mid14_small (hm : 2 ≤ m) (hu : m ≤ 2.55) (hx : m ≤ x)
    (hw : m*x ≤ 7.2) (hr : 1 ≤ r) (he : r*gaussianOmega (m-x) = m) :
    m^2/2+m*hazardScale (m-x)-(log r-log (1+r)/2) ≤ inter11Curve14 (m*x) := by
  have hp : 0 < m := by linarith only [hm]
  have hc := inter11_credit15 hx hm hr he
  rcases le_total x (m+0.5) with h|h
  · have hz := hazardScale_bound (m-x)
    rw [neg_sub,max_eq_left (sub_nonneg.mpr hx)] at hz
    have hh := inter11_mid14_span (c := 0.875*m-0.28) (d := 0.58)
      hp (by norm_num) (by norm_num : (0:ℝ) < 0.5)
      (sub_nonneg.mpr hx) (by linarith only [h]) le_rfl
      (by linarith only [inter11_mid140 hm hu]) (by linarith only [inter11_mid141 hm hu])
    rw [show m+(x-m)=x by ring] at hh
    linarith only [hh,hc,mul_le_mul_of_nonneg_left hz hp.le]
  have hz := mul_le_mul_of_nonneg_left (inter11_hazard_far h) hp.le
  have hu' : m ≤ 2.45 := by
    linarith only [hw,mul_le_mul_of_nonneg_left h hp.le,sq_nonneg (m-2.45)]
  rcases le_total x (m+1) with h'|h'
  · have hh := inter11_mid14_span (c := 0.8*m-0.28) (d := 0.58)
      hp (by norm_num) (by norm_num : (0.5:ℝ) < 1)
      (show 0.5 ≤ x-m by linarith only [h]) (by linarith only [h']) (by norm_num)
      (by linarith only [inter11_mid141 hm hu,hm]) (by linarith only [inter11_mid142 hm hu'])
    rw [show m+(x-m)=x by ring] at hh
    linarith only [hh,hc,hz]
  have hu2 : m ≤ 2.24 := by
    linarith only [hw,mul_le_mul_of_nonneg_left h' hp.le,sq_nonneg (m-2.24)]
  have hh := inter11_mid14_interval (by positivity) (mul_le_mul_of_nonneg_left h' hp.le) hw
    (by linarith only [hu2] : 0.8*m+0.35 ≤ 2.16) (inter11_mid142 hm hu')
  linarith only [hh,hz,inter11_credit_weak hr]

theorem inter11_mid14_large (hm : 2.55 ≤ m) (hx : m ≤ x)
    (hw : m*x ≤ 7.2) (hr : 1 ≤ r) (he : r*gaussianOmega (m-x) = m) :
    m^2/2+m*hazardScale (m-x)-(log r-log (1+r)/2) ≤ inter11Curve14 (m*x) := by
  have hp : 0 < m := by linarith only [hm]
  have hx0 := hp.trans_le hx
  have hz := hazardScale_bound (m-x)
  rw [neg_sub,max_eq_left (sub_nonneg.mpr hx)] at hz
  have ht : x-m+0.8 ≤ 1.08 := by
    linarith only [hw,hm,mul_le_mul_of_nonneg_right hm hx0.le]
  have hs : 2.36 ≤ r := by linarith only [inter11_credit_shift hx hr he hm ht]
  have hh := inter11_credit_lower hr (show (0:ℝ) < 0.6 by norm_num)
    (by linarith only [hs,sq_nonneg (r-2.36)])
  have h1 : m*(m+0) ≤ m*x := by linarith only [mul_le_mul_of_nonneg_left hx hp.le]
  have hu : m ≤ 2.69 := by linarith only [h1,hw,sq_nonneg (m-2.69)]
  have hc := inter11_mid14_interval (by positivity) h1 hw
    (by linarith only [hu] : 0.875*m+(-0.23) ≤ 2.16) (inter11_mid143 hm hu)
  linarith only [hc,hh,mul_le_mul_of_nonneg_left hz hp.le]

end Selection
