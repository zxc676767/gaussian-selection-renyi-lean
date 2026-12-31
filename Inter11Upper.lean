import Full10Closed

noncomputable section
open Real Set Profiles
namespace Selection

variable {β m u v a b w : ℝ}

def inter11Bound (u : ℝ) := 48*u/(48+u)

theorem inter11_bound_log (hb : 0 < β) (hu : β ≤ 1/24) (hw : 0 < w) :
    inter11Bound w < log (1+β*w)/β := by
  rw [lt_div_iff₀ hb]
  apply lt_of_le_of_lt _ (localCut_log (mul_pos hb hw))
  rw [inter11Bound,div_mul_eq_mul_div,div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right hu (show 0 ≤ β*w^2 by positivity)]

theorem inter11_bound_cap (hw : 0 < w) (hh : inter11Bound w < 16.15) : w ≤ 24.35 := by
  rw [inter11Bound,div_lt_iff₀ (by positivity)] at hh
  linarith only [hh]

theorem inter11_bound_score (hm : 2.44 ≤ m) (hu : m ≤ 2.9) :
    m^2/2+0.875*m+0.15 ≤ inter11Bound (m^2) := by
  have h := sub_nonneg.mpr hm
  have g := sub_nonneg.mpr hu
  rw [inter11Bound,le_div_iff₀ (by positivity)]
  linarith only [pow_nonneg h 4, mul_nonneg (pow_nonneg h 3) g,
    mul_nonneg (sq_nonneg (m-2.44)) (sq_nonneg (2.9-m)), mul_nonneg h (pow_nonneg g 3),
    pow_nonneg g 4]

theorem inter11_bound_interval (ha : 0 < a) (h : a ≤ w) (hu : w ≤ 24.35)
    (hb : b ≤ 3.97) (hl : a/2+b ≤ inter11Bound a) :
    w/2+b ≤ inter11Bound w := by
  have hw := ha.trans_le h
  rcases h.eq_or_lt with he|he
  · rwa [←he]
  have hi : 24.35/2+b ≤ inter11Bound 24.35 := by
    unfold inter11Bound
    norm_num
    linarith only [hb]
  have hh : 0 < 24.35-a := sub_pos.mpr (he.trans_le hu)
  rw [inter11Bound,le_div_iff₀ (by positivity)] at hl hi ⊢
  apply le_of_mul_le_mul_left _ hh
  linarith only [mul_le_mul_of_nonneg_left hl (sub_nonneg.mpr hu),
    mul_le_mul_of_nonneg_left hi (sub_nonneg.mpr h),
    mul_nonneg hh.le (mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hu))]

theorem inter11_bound_mid (hm : 2.9 ≤ m) (hu : m ≤ 4.1) :
    m^2/2+0.875*m+0.35 ≤ inter11Bound (m^2) := by
  have h := sub_nonneg.mpr hm
  have g := sub_nonneg.mpr hu
  rw [inter11Bound,le_div_iff₀ (by positivity)]
  linarith only [pow_nonneg h 4, mul_nonneg (pow_nonneg h 3) g,
    mul_nonneg (sq_nonneg (m-2.9)) (sq_nonneg (4.1-m)), mul_nonneg h (pow_nonneg g 3),
    pow_nonneg g 4]

theorem inter11_bound_positive {x : ℝ} (hm : 2.44 ≤ m) (hu : m ≤ 5)
    (hx : 0 < x) (hxm : x ≤ m) :
    1.28*x+x^2/3 ≤ inter11Bound (m*x) := by
  have h1 := sub_nonneg.mpr hm
  have h2 := sub_nonneg.mpr hu
  have hh : (1.28+m/3)*(48+m*m) ≤ 48*m := by
    linarith only [pow_nonneg h1 3,pow_nonneg h2 3,
      mul_nonneg h1 (sq_nonneg (5-m)),mul_nonneg h2 (sq_nonneg (m-2.44))]
  have hm0 := hx.trans_le hxm
  have h3 : (1.28+x/3)*(48+m*x) ≤ 48*m := by
    refine le_trans ?_ hh
    apply mul_le_mul _ _ (by positivity) (by positivity)
    · linarith only [hxm]
    linarith only [mul_le_mul_of_nonneg_left hxm hm0.le]
  rw [inter11Bound,le_div_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right h3 hx.le]

end Selection
