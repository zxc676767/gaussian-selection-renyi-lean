import Full10Closed

noncomputable section
open Real Set Profiles
namespace Selection

variable {β m u v a b w : ℝ}

def inter11Pade (u : ℝ) := 56*u/(56+u)

theorem inter11_pade_log (hb : 0 < β) (hu : β ≤ 1/28) (hw : 0 < w) :
    inter11Pade w < log (1+β*w)/β := by
  rw [lt_div_iff₀ hb]
  apply lt_of_le_of_lt _ (localCut_log (mul_pos hb hw))
  rw [inter11Pade,div_mul_eq_mul_div,div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right hu (show 0 ≤ β*w^2 by positivity)]

theorem inter11_pade_cap (hw : 0 < w) (hh : inter11Pade w < 18) : w ≤ 26.53 := by
  rw [inter11Pade,div_lt_iff₀ (by positivity)] at hh
  linarith only [hh]

theorem inter11_pade_score (hm : 2.64 ≤ m) (hu : m ≤ 5) :
    m^2/2+0.875*m+0.4 ≤ inter11Pade (m^2) := by
  have h := sub_nonneg.mpr hm
  have g := sub_nonneg.mpr hu
  rw [inter11Pade,le_div_iff₀ (by positivity)]
  linarith only [pow_nonneg h 4, mul_nonneg (pow_nonneg h 3) g,
    mul_nonneg (sq_nonneg (m-2.64)) (sq_nonneg (5-m)), mul_nonneg h (pow_nonneg g 3),
    pow_nonneg g 4]

theorem inter11_pade_interval (ha : 0 < a) (h : a ≤ w) (hu : w ≤ 26.53)
    (hb : b ≤ 4.4) (hl : a/2+b ≤ inter11Pade a) :
    w/2+b ≤ inter11Pade w := by
  have hw := ha.trans_le h
  rcases h.eq_or_lt with he|he
  · rwa [←he]
  have hi : 26.53/2+b ≤ inter11Pade 26.53 := by
    unfold inter11Pade
    norm_num
    linarith only [hb]
  have hh : 0 < 26.53-a := sub_pos.mpr (he.trans_le hu)
  rw [inter11Pade,le_div_iff₀ (by positivity)] at hl hi ⊢
  apply le_of_mul_le_mul_left _ hh
  linarith only [mul_le_mul_of_nonneg_left hl (sub_nonneg.mpr hu),
    mul_le_mul_of_nonneg_left hi (sub_nonneg.mpr h),
    mul_nonneg hh.le (mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hu))]

theorem inter11_pade_move (hu : 5.38 ≤ u) (hv : 6.96 ≤ v) (h : u ≤ v) :
    inter11Pade v-0.815*(v-u) ≤ inter11Pade u := by
  have hu0 : 0 < u := by linarith only [hu]
  have hv0 := hu0.trans_le h
  have hh : 3136 ≤ 0.815*(56+v)*(56+u) := by
    have h1 : 61.38 ≤ 56+u := by linarith only [hu]
    have h2 : 62.96 ≤ 56+v := by linarith only [hv]
    linarith only [mul_le_mul h1 h2 (by norm_num) (by positivity)]
  rw [inter11Pade,inter11Pade,le_div_iff₀ (by positivity),sub_mul,div_mul_eq_mul_div,
    sub_le_iff_le_add,div_le_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right hh (sub_nonneg.mpr h)]

theorem inter11_pade_positive {y : ℝ} (hm : 2.64 ≤ m) (hy : 0 ≤ y)
    (h : m+2*y ≤ 3.84) :
    m^2/2+m*(0.56+0.31*(5/4-y))-(0.38+0.39*y) ≤ inter11Pade (m*(m-y)) := by
  have hp : 0 < m := by linarith only [hm]
  have hl : 5.38 ≤ m*(m-y) := by
    linarith only [mul_le_mul hm (show 2.04 ≤ m-y by linarith only [hm,h])
      (by norm_num) hp.le]
  have hu : 6.96 ≤ m^2 := by linarith only [pow_le_pow_left₀ (by norm_num) hm 2]
  have hv : m*(m-y) ≤ m^2 := by linarith only [mul_nonneg hp.le hy]
  have h5 : m ≤ 5 := by linarith only [h,hy]
  have h1 := inter11_pade_score hm h5
  have h2 := inter11_pade_move hl hu hv
  linarith only [h1,h2, hm,sq_nonneg (m-2.64),
    mul_le_mul_of_nonneg_left h (show 0 ≤ 0.505*m-0.39 by linarith only [hm])]

end Selection
