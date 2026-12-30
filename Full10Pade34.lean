import Full10Log

/-! Separate logarithmic comparisons below and above score times gap 34. -/
noncomputable section
open Set Real MeasureTheory ProbabilityTheory Filter
open scoped Topology
namespace Selection

variable {β x m r : ℝ}

theorem full10_compare34 (hx : 34 ≤ x) :
    short9AmpPade x ≤ 68*x/(136+x)+68*x/(136+3*x) := by
  have hp : 0 < x := by linarith only [hx]
  rw [short9AmpPade,div_add_div _ _ (by positivity) (by positivity),
    div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right hx (sq_nonneg x),sq_nonneg x]

theorem full10_pade34 (hb : 0 < β) (hu : β ≤ 1/34) (hx : 34 ≤ x) :
    short9AmpPade x < log (1+β*x)/β := by
  have hp : 0 < x := by linarith only [hx]
  rw [lt_div_iff₀ hb]
  apply lt_of_le_of_lt _ (full10_log (mul_pos hb hp))
  apply le_trans (mul_le_mul_of_nonneg_right (full10_compare34 hx) hb.le)
  rw [add_mul,div_mul_eq_mul_div,div_mul_eq_mul_div]
  apply add_le_add
  · rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right hu (show 0 ≤ β*x^2 by positivity)]
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right hu (show 0 ≤ β*x^2 by positivity)]

def full10Pade34 (w : ℝ) := 68*w/(68+w)

theorem full10_v_pade (hb : 0 < β) (hu : β ≤ 1/34) (hw : 0 < x) :
    full10Pade34 x < log (1+β*x)/β := by
  rw [lt_div_iff₀ hb]
  apply lt_of_le_of_lt _ (localCut_log (mul_pos hb hw))
  rw [full10Pade34,div_mul_eq_mul_div,div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right hu (show 0 ≤ β*x^2 by positivity)]

set_option maxHeartbeats 700000 in
theorem full10_v_negative (hm : 3.75 ≤ m) (hu : m ≤ 5) (hx : m ≤ x) (he : m*x ≤ 34)
    (hr : 1 ≤ r) :
    m^2/2 + m*hazardScale (m-x) - (log r - log (1+r)/2) ≤ full10Pade34 (m*x) := by
  have hp : 0 < m := by linarith
  have ht : 0 < x := hp.trans_le hx
  have hf : 0 < r := by linarith
  have hh := log_le_log (by positivity : 0 < 1+r) (show 1+r ≤ 2*r by linarith)
  rw [log_mul (by norm_num) hf.ne'] at hh
  have hb : -(log r - log (1+r)/2) ≤ 0.35 := by linarith [log_two_lt_d9,log_nonneg hr]
  have hzeta := hazardScale_bound (m-x)
  rw [neg_sub,max_eq_left (sub_nonneg.mpr hx)] at hzeta
  have hm2 : m^2 ≤ m*x := by linarith only [mul_le_mul_of_nonneg_left hx hp.le]
  rcases le_total (m*x) 20 with ha|ha
  · have hk : m^2/2 + m*hazardScale (m-x) - (log r - log (1+r)/2) ≤ (77/100)*(m*x) := by
      linarith only [hb,mul_le_mul_of_nonneg_left hzeta hp.le,hm2,hm,sq_nonneg (m-3.75)]
    exact le_trans hk (by
      rw [full10Pade34,le_div_iff₀ (by positivity)]
      linarith only [mul_le_mul_of_nonneg_right ha (show 0 ≤ m*x by positivity),
        show 0 ≤ m*x by positivity])
  have hk : m^2/2 + m*hazardScale (m-x) - (log r - log (1+r)/2) ≤ m*x/2+4.725 := by
    linarith only [hb,mul_le_mul_of_nonneg_left hzeta hp.le,hu]
  exact le_trans hk (by
    rw [full10Pade34,le_div_iff₀ (by positivity)]
    linarith only [mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr he),ha,he])

theorem full10_v_endpoint (hm : 3.75 ≤ m) (hu : m ≤ 5) :
    m^2/2+0.56*m-1.27 ≤ full10Pade34 (m*(m-5/4)) := by
  have h0 := sub_nonneg.mpr hm
  have h1 : m-3.75 ≤ 1.25 := by linarith only [hu]
  have ht : 0 < m-5/4 := by linarith only [hm]
  have hp : 0 < m := by linarith only [hm]
  rw [full10Pade34,le_div_iff₀ (by positivity)]
  linarith only [pow_le_pow_left₀ h0 h1 2,pow_le_pow_left₀ h0 h1 3,
    pow_le_pow_left₀ h0 h1 4,sq_nonneg (m-3.75),h0,
    mul_le_mul_of_nonneg_left h1 h0,mul_le_mul_of_nonneg_left h1 (sq_nonneg (m-3.75)),
    mul_le_mul_of_nonneg_left h1 (pow_nonneg h0 3)]

theorem full10_v_move {u w : ℝ} (hu : 0 ≤ u) (h : u ≤ w) (hw : w ≤ 25) :
    full10Pade34 u+0.53*(w-u) ≤ full10Pade34 w := by
  have ha := hu.trans h
  rw [full10Pade34,full10Pade34,le_div_iff₀ (by positivity),add_mul,div_mul_eq_mul_div,
    ← le_sub_iff_add_le,div_le_iff₀ (by positivity)]
  have hh : 0.53*(68+w)*(68+u) ≤ 4624 := by
    have h1 : 68+w ≤ 93 := by linarith only [hw]
    have h2 : 68+u ≤ 93 := by linarith only [hw,h]
    linarith only [mul_le_mul h1 h2 (by positivity) (by norm_num)]
  linarith only [mul_le_mul_of_nonneg_right hh (sub_nonneg.mpr h)]

theorem full10_v_positive (hm : 3.75 ≤ m) (hu : m ≤ 5) (hx : 0 ≤ m-x) (hy : m-x ≤ 5/4)
    (hr : 1 ≤ r) (he : r*gaussianOmega (m-x) = m) :
    m^2/2 + m*hazardScale (m-x) - (log r - log (1+r)/2) ≤ full10Pade34 (m*x) := by
  have hp : 0 < m := by linarith only [hm]
  have ht : 0 < m-5/4 := by linarith only [hm]
  have hw : m*x ≤ 25 := by
    linarith only [pow_le_pow_left₀ hp.le hu 2,mul_le_mul_of_nonneg_left hx hp.le]
  have hv := full10_v_move (u := m*(m-5/4)) (by positivity)
    (mul_le_mul_of_nonneg_left (by linarith only [hy]) hp.le) hw
  linarith only [hv,hy,full10_v_endpoint hm hu,short9_amp_credit hm hr hx hy he,
    mul_le_mul_of_nonneg_left (positive_scale hx hy) hp.le,
    mul_le_mul_of_nonneg_right hm (sub_nonneg.mpr hy)]


end Selection
