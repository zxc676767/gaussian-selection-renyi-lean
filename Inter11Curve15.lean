import Full10Closed

noncomputable section
open Real Set Profiles
namespace Selection

variable {β m u v a b w : ℝ}

def inter11Curve (u : ℝ) := 30*u/(30+u)

theorem inter11_curve_log (hb : 0 < β) (hu : β ≤ 1/15) (hw : 0 < w) :
    inter11Curve w < log (1+β*w)/β := by
  rw [lt_div_iff₀ hb]
  apply lt_of_le_of_lt _ (localCut_log (mul_pos hb hw))
  rw [inter11Curve,div_mul_eq_mul_div,div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right hu (show 0 ≤ β*w^2 by positivity)]

theorem inter11_curve_cap (hw : 0 < w) (hh : inter11Curve w < 7) : w ≤ 9.14 := by
  rw [inter11Curve,div_lt_iff₀ (by positivity)] at hh
  linarith only [hh]

theorem inter11_curve_interval (ha : 0 < a) (h : a ≤ w) (hu : w ≤ 9.14)
    (hb : b ≤ 2.435) (hl : a/2+b ≤ inter11Curve a) :
    w/2+b ≤ inter11Curve w := by
  have hw := ha.trans_le h
  rcases h.eq_or_lt with he|he
  · rwa [←he]
  have hi : 9.14/2+b ≤ inter11Curve 9.14 := by
    unfold inter11Curve
    norm_num
    linarith only [hb]
  have hh : 0 < 9.14-a := sub_pos.mpr (he.trans_le hu)
  rw [inter11Curve,le_div_iff₀ (by positivity)] at hl hi ⊢
  apply le_of_mul_le_mul_left _ hh
  linarith only [mul_le_mul_of_nonneg_left hl (sub_nonneg.mpr hu),
    mul_le_mul_of_nonneg_left hi (sub_nonneg.mpr h),
    mul_nonneg hh.le (mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hu))]

variable {y c d : ℝ}

theorem inter11_curve_span (hm : 0 < m) (hd : 0 ≤ d) (h : a < b)
    (h1 : a ≤ y) (h2 : y ≤ b) (ha : 0 ≤ a)
    (hl : m*(m+a)/2+(c+d*a) ≤ inter11Curve (m*(m+a)))
    (hr : m*(m+b)/2+(c+d*b) ≤ inter11Curve (m*(m+b))) :
    m*(m+y)/2+(c+d*y) ≤ inter11Curve (m*(m+y)) := by
  have hy := ha.trans h1
  have hb := ha.trans h.le
  rw [inter11Curve,le_div_iff₀ (by positivity)] at hl hr ⊢
  apply le_of_mul_le_mul_left _ (sub_pos.mpr h)
  have hh := mul_nonneg (sub_nonneg.mpr h.le) (mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr h2))
  linarith only [mul_le_mul_of_nonneg_left hl (sub_nonneg.mpr h2),
    mul_le_mul_of_nonneg_left hr (sub_nonneg.mpr h1),
    mul_nonneg (show 0 ≤ m*(m/2+d) by positivity) hh]

theorem inter11_curve0 (hm : 2 ≤ m) (hu : m ≤ 2.55) :
    m*(m+0)/2+(0.875*m+(-0.28)) ≤ inter11Curve (m*(m+0)) := by
  have hp : 0 < m := by linarith only [hm]
  have h := sub_nonneg.mpr hm
  have g := sub_nonneg.mpr hu
  rw [inter11Curve,le_div_iff₀ (by positivity)]
  linarith only [pow_nonneg h 4, mul_nonneg (pow_nonneg h 3) g,
    mul_nonneg (sq_nonneg (m-2)) (sq_nonneg (2.55-m)), mul_nonneg h (pow_nonneg g 3),
    pow_nonneg g 4]

theorem inter11_curve1 (hm : 2 ≤ m) (hu : m ≤ 2.55) :
    m*(m+0.5)/2+(0.875*m+(0.01)) ≤ inter11Curve (m*(m+0.5)) := by
  have hp : 0 < m := by linarith only [hm]
  have h := sub_nonneg.mpr hm
  have g := sub_nonneg.mpr hu
  rw [inter11Curve,le_div_iff₀ (by positivity)]
  linarith only [pow_nonneg h 4, mul_nonneg (pow_nonneg h 3) g,
    mul_nonneg (sq_nonneg (m-2)) (sq_nonneg (2.55-m)), mul_nonneg h (pow_nonneg g 3),
    pow_nonneg g 4]

theorem inter11_curve2 (hm : 2 ≤ m) (hu : m ≤ 2.55) :
    m*(m+1)/2+(0.8*m+(0.35)) ≤ inter11Curve (m*(m+1)) := by
  have hp : 0 < m := by linarith only [hm]
  have h := sub_nonneg.mpr hm
  have g := sub_nonneg.mpr hu
  rw [inter11Curve,le_div_iff₀ (by positivity)]
  linarith only [pow_nonneg h 4, mul_nonneg (pow_nonneg h 3) g,
    mul_nonneg (sq_nonneg (m-2)) (sq_nonneg (2.55-m)), mul_nonneg h (pow_nonneg g 3),
    pow_nonneg g 4]

theorem inter11_curve3 (hm : 2.55 ≤ m) (hu : m ≤ 3.03) :
    m*(m+0)/2+(0.875*m+(-0.22)) ≤ inter11Curve (m*(m+0)) := by
  have hp : 0 < m := by linarith only [hm]
  have h := sub_nonneg.mpr hm
  have g := sub_nonneg.mpr hu
  rw [inter11Curve,le_div_iff₀ (by positivity)]
  linarith only [pow_nonneg h 4, mul_nonneg (pow_nonneg h 3) g,
    mul_nonneg (sq_nonneg (m-2.55)) (sq_nonneg (3.03-m)), mul_nonneg h (pow_nonneg g 3),
    pow_nonneg g 4]

theorem inter11_curve4 (hm : 2.55 ≤ m) (hu : m ≤ 2.88) :
    m*(m+0.32)/2+(0.875*m+(-0.125)) ≤ inter11Curve (m*(m+0.32)) := by
  have hp : 0 < m := by linarith only [hm]
  have h := sub_nonneg.mpr hm
  have g := sub_nonneg.mpr hu
  rw [inter11Curve,le_div_iff₀ (by positivity)]
  linarith only [pow_nonneg h 4, mul_nonneg (pow_nonneg h 3) g,
    mul_nonneg (sq_nonneg (m-2.55)) (sq_nonneg (2.88-m)), mul_nonneg h (pow_nonneg g 3),
    pow_nonneg g 4]

theorem inter11_curve5 (hm : 2.55 ≤ m) (hu : m ≤ 2.79) :
    m*(m+0.5)/2+(0.875*m+(-0.06)) ≤ inter11Curve (m*(m+0.5)) := by
  have hp : 0 < m := by linarith only [hm]
  have h := sub_nonneg.mpr hm
  have g := sub_nonneg.mpr hu
  rw [inter11Curve,le_div_iff₀ (by positivity)]
  linarith only [pow_nonneg h 4, mul_nonneg (pow_nonneg h 3) g,
    mul_nonneg (sq_nonneg (m-2.55)) (sq_nonneg (2.79-m)), mul_nonneg h (pow_nonneg g 3),
    pow_nonneg g 4]

end Selection
