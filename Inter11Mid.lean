import Full10Closed

noncomputable section
open Real Set Profiles
namespace Selection

variable {β m u v a b w : ℝ}

def inter11Mid (u : ℝ) := 36*u/(36+u)

theorem inter11_mid_log (hb : 0 < β) (hu : β ≤ 1/18) (hw : 0 < w) :
    inter11Mid w < log (1+β*w)/β := by
  rw [lt_div_iff₀ hb]
  apply lt_of_le_of_lt _ (localCut_log (mul_pos hb hw))
  rw [inter11Mid,div_mul_eq_mul_div,div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right hu (show 0 ≤ β*w^2 by positivity)]

theorem inter11_mid_cap (hw : 0 < w) (hh : inter11Mid w < 9.4) : w ≤ 12.73 := by
  rw [inter11Mid,div_lt_iff₀ (by positivity)] at hh
  linarith only [hh]

theorem inter11_mid_interval (ha : 0 < a) (h : a ≤ w) (hu : w ≤ 12.73)
    (hb : b ≤ 3.03) (hl : a/2+b ≤ inter11Mid a) :
    w/2+b ≤ inter11Mid w := by
  have hw := ha.trans_le h
  rcases h.eq_or_lt with he|he
  · rwa [←he]
  have hi : 12.73/2+b ≤ inter11Mid 12.73 := by
    unfold inter11Mid
    norm_num
    linarith only [hb]
  have hh : 0 < 12.73-a := sub_pos.mpr (he.trans_le hu)
  rw [inter11Mid,le_div_iff₀ (by positivity)] at hl hi ⊢
  apply le_of_mul_le_mul_left _ hh
  linarith only [mul_le_mul_of_nonneg_left hl (sub_nonneg.mpr hu),
    mul_le_mul_of_nonneg_left hi (sub_nonneg.mpr h),
    mul_nonneg hh.le (mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hu))]

theorem inter11_mid_first (hm : 2.24 ≤ m) (hu : m ≤ 3.57) :
    m*(m+0)/2+(0.875*m+(-0.1)) ≤ inter11Mid (m*(m+0)) := by
  have hp : 0 < m := by linarith only [hm]
  have h := sub_nonneg.mpr hm
  have g := sub_nonneg.mpr hu
  rw [inter11Mid,le_div_iff₀ (by positivity)]
  linarith only [pow_nonneg h 4, mul_nonneg (pow_nonneg h 3) g,
    mul_nonneg (sq_nonneg (m-2.24)) (sq_nonneg (3.57-m)), mul_nonneg h (pow_nonneg g 3),
    pow_nonneg g 4]

theorem inter11_mid_second (hm : 2.24 ≤ m) (hu : m ≤ 3.2) :
    m*(m+0.35)/2+(0.875*m+(0.12)) ≤ inter11Mid (m*(m+0.35)) := by
  have hp : 0 < m := by linarith only [hm]
  have h := sub_nonneg.mpr hm
  have g := sub_nonneg.mpr hu
  rw [inter11Mid,le_div_iff₀ (by positivity)]
  linarith only [pow_nonneg h 4, mul_nonneg (pow_nonneg h 3) g,
    mul_nonneg (sq_nonneg (m-2.24)) (sq_nonneg (3.2-m)), mul_nonneg h (pow_nonneg g 3),
    pow_nonneg g 4]

theorem inter11_mid_third (hm : 2.24 ≤ m) (hu : m ≤ 2.9) :
    m*(m+0.8)/2+(0.875*m+(0.35)) ≤ inter11Mid (m*(m+0.8)) := by
  have hp : 0 < m := by linarith only [hm]
  have h := sub_nonneg.mpr hm
  have g := sub_nonneg.mpr hu
  rw [inter11Mid,le_div_iff₀ (by positivity)]
  linarith only [pow_nonneg h 4, mul_nonneg (pow_nonneg h 3) g,
    mul_nonneg (sq_nonneg (m-2.24)) (sq_nonneg (2.9-m)), mul_nonneg h (pow_nonneg g 3),
    pow_nonneg g 4]

theorem inter11_mid_fourth (hm : 2.9 ≤ m) (hu : m ≤ 3.2) :
    m*(m+0.8)/2+(0.875*m+(0.22)) ≤ inter11Mid (m*(m+0.8)) := by
  have hp : 0 < m := by linarith only [hm]
  have h := sub_nonneg.mpr hm
  have g := sub_nonneg.mpr hu
  rw [inter11Mid,le_div_iff₀ (by positivity)]
  linarith only [pow_nonneg h 4, mul_nonneg (pow_nonneg h 3) g,
    mul_nonneg (sq_nonneg (m-2.9)) (sq_nonneg (3.2-m)), mul_nonneg h (pow_nonneg g 3),
    pow_nonneg g 4]

theorem inter11_mid_fifth {x : ℝ} (hm : 2.24 ≤ m) (hu : m ≤ 3.84)
    (hx : 0 < x) (hxm : x ≤ m) :
    1.28*(0.75*x)+(0.75*x)^2/3+(x-0.75*x)*m ≤ inter11Mid (m*x) := by
  have h1 := sub_nonneg.mpr hm
  have h2 := sub_nonneg.mpr hu
  have hh : (0.96+0.4375*m)*(36+m*m) ≤ 36*m := by
    linarith only [pow_nonneg h1 3,pow_nonneg h2 3,
      mul_nonneg h1 (sq_nonneg (3.84-m)),mul_nonneg h2 (sq_nonneg (m-2.24))]
  have hm0 := hx.trans_le hxm
  have h3 : (0.96+0.25*m+0.1875*x)*(36+m*x) ≤ 36*m := by
    refine le_trans ?_ hh
    apply mul_le_mul _ _ (by positivity) (by positivity)
    · linarith only [hxm]
    linarith only [mul_le_mul_of_nonneg_left hxm hm0.le]
  rw [inter11Mid,le_div_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right h3 hx.le]

end Selection
