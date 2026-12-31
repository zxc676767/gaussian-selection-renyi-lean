import Inter11Boost
import Inter11Pade

noncomputable section
open Real Set Profiles
namespace Selection

variable {n : ℕ} {p v : Fin n → ℝ} {α h x m r y : ℝ}

theorem inter11_pade_negative (hm : 2.64 ≤ m) (hu : m ≤ 5)
    (hx : m ≤ x) (hw : m*x ≤ 26.53) (hr : 1 ≤ r) (he : r*gaussianOmega (m-x) = m) :
    m^2/2+m*hazardScale (m-x)-(log r-log (1+r)/2) ≤ inter11Pade (m*x) := by
  have hp : 0 < m := by linarith only [hm]
  have h0 := zero_lt_one.trans_le hr
  have h1 : m^2 ≤ m*x := by linarith only [mul_le_mul_of_nonneg_left hx hp.le]
  have h2 := inter11_pade_score hm hu
  have h3 := hazardScale_bound (m-x)
  rw [neg_sub,max_eq_left (sub_nonneg.mpr hx)] at h3
  have h4 := mul_le_mul_of_nonneg_left h3 hp.le
  rcases le_total m 4.5 with h|h
  · have hh := log_le_log (by positivity : 0 < 1+r) (show 1+r ≤ 2*r by linarith)
    rw [log_mul (by norm_num) h0.ne'] at hh
    have hc := inter11_pade_interval (sq_pos_of_pos hp) h1 hw (b := 0.875*m+0.35)
      (by linarith only [h]) (by linarith only [h2])
    linarith only [hc,h4,hh,log_two_lt_d9,log_nonneg hr]
  have h5 : x ≤ 5.9 := by
    linarith only [mul_le_mul_of_nonneg_right h (hp.trans_le hx).le,hw]
  have hw' : gaussianOmega (m-x) ≤ 2.2 := by
    have hh := millsL_strict.monotone (sub_nonpos.mpr hx)
    unfold millsL at hh
    linarith only [hh,strong_omega_zero.2,h5,h]
  have h6 : 2 ≤ r := by
    linarith only [h,he,mul_le_mul_of_nonneg_left hw' h0.le]
  have hh := log_le_log (by positivity : 0 < 1+r)
    (show 1+r ≤ r*r by linarith only [h6,sq_nonneg (r-2)])
  rw [log_mul h0.ne' h0.ne'] at hh
  have hc := inter11_pade_interval (sq_pos_of_pos hp) h1 hw (b := 0.875*m)
    (by linarith only [hu]) (by linarith only [h2])
  linarith only [hc,h4,hh]

set_option maxHeartbeats 1000000 in
theorem PriceSolution.inter11_no_contact (hs : PriceSolution α h p v)
    (ha : 1 < α) (hr : α-1 ≤ 1/28)
    (hu : gaussianM p v 0 ≤ 1.28) (ht : 0 < x)
    (hc : ∀ s ∈ Icc 0 x, deriv (gaussianM p v) s < 1-1/3)
    (hz : secantNumerator (logGap (gaussianJ p v)) (gaussianM p v) (α-1) x = 0) :
    18 ≤ logGap (gaussianJ p v) x := by
  by_contra! h18
  let m := gaussianM p v x
  let r := m/gaussianOmega (m-x)
  have he : r*gaussianOmega (m-x) = m := div_mul_cancel₀ _ (gaussianOmega_pos _).ne'
  have hb := sub_pos.mpr ha
  have hp : 0 < m := gaussianM_pos hs.law v _
  have hh := hs.full10_critical ha (hs.full10_window quad10_closed) x ht hz
  have hm : 2.64 ≤ m := (hs.inter11_boost hr ht.le hh.le).le
  have hy : m+2*(m-x) ≤ 3.84 := by
    have hw := short9_drift hs.law ht (by norm_num : (0:ℝ)<3) hc
    unfold m
    linarith only [hu,hw]
  have hlog : log (1+(α-1)*(m*x))/(α-1) ≤ logGap (gaussianJ p v) x := by
    rw [mul_comm m x,←mul_assoc]
    unfold secantNumerator at hz
    have h := congrArg Real.log (sub_eq_zero.mp hz)
    rw [log_mul (exp_pos _).ne' (by positivity),log_exp,log_one] at h
    rw [div_le_iff₀ hb]
    unfold m
    linarith only [h]
  have hlt := (inter11_pade_log hb hr (mul_pos hp ht)).trans_le hlog
  have hw := inter11_pade_cap (mul_pos hp ht) (hlt.trans h18)
  obtain ⟨_,_,_,hv⟩ := hs.price
  obtain ⟨hr1,hk⟩ := tilt_power_bound hs.law (fun i hi => (hv i hi).1) hs.top
    (x := x) (by linarith only [hm,hy]) rfl he
  rcases le_total m 5 with h5|h5
  · refine hlt.not_le (hk.trans ?_)
    rcases le_total m x with hx|hx
    · exact inter11_pade_negative hm h5 hx hw hr1 he
    have hy0 := sub_nonneg.mpr hx
    have hy' : m-x ≤ 5/4 := by linarith only [hy,hm]
    have hs' := inter11_pade_positive hm hy0 hy
    rw [sub_sub_cancel] at hs'
    change m^2/2+m*hazardScale (m-x)-(log r-log (1+r)/2) ≤ inter11Pade (m*x)
    linarith only [hs',inter11_credit_pos hm hr1 hy0 he,
      mul_le_mul_of_nonneg_left (positive_scale hy0 hy') hp.le]
  have hmx : m ≤ x := by linarith only [hy,h5]
  have hsmall : (α-1)*m^2 < 1 := by
    linarith only [mul_le_mul_of_nonneg_right hr (sq_nonneg m),hw,
      mul_le_mul_of_nonneg_left hmx hp.le]
  rw [mul_comm m x,←mul_assoc] at hlog
  exact ((gaussian_long_gap hs.law (fun i hi => (hv i hi).1) hs.top x h5
    (show m-x ≤ 5/4 by linarith only [hmx])).trans (long_contact_conflict ht hp hb hsmall)).not_le hlog

end Selection
