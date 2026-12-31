import Inter11Strength
import Inter11Credit
import Inter11Upper

noncomputable section
open Real Set Profiles
namespace Selection

variable {n : ℕ} {p v : Fin n → ℝ} {α h : ℝ}
variable {m r x : ℝ}

theorem inter11_bound_negative (hm : 2.44 ≤ m) (hx : m ≤ x)
    (hw : m*x ≤ 24.35) (hr : 1 ≤ r) (he : r*gaussianOmega (m-x) = m) :
    m^2/2+m*hazardScale (m-x)-(log r-log (1+r)/2) ≤ inter11Bound (m*x) := by
  have hp : 0 < m := by linarith only [hm]
  have h1 : m^2 ≤ m*x := by linarith only [mul_le_mul_of_nonneg_left hx hp.le]
  have h3 := hazardScale_bound (m-x)
  rw [neg_sub,max_eq_left (sub_nonneg.mpr hx)] at h3
  have h4 := mul_le_mul_of_nonneg_left h3 hp.le
  have h5 := inter11_credit_weak hr
  rcases le_total m 2.9 with h|h
  · rcases le_total x (m+1) with h'|h'
    · have hs : 1.35 ≤ r := by
        have ht : x-m+0.8 ≤ 1.8 := by linarith only [h']
        linarith only [inter11_credit_shift hx hr he hm ht]
      have hh := inter11_credit_small hr (show (0:ℝ) < 0.3 by norm_num)
        (by linarith only [hs,sq_nonneg (r-1.35)])
      have hc := inter11_bound_interval (sq_pos_of_pos hp) h1 hw (b := 0.875*m+0.15)
        (by linarith only [h]) (by linarith only [inter11_bound_score hm h])
      linarith only [hc,h4,hh]
    have ht : 8.39 ≤ m*x := by
      linarith only [mul_le_mul hm (show 3.44 ≤ x by linarith only [hm,h']) (by norm_num) hp.le]
    have hc := inter11_bound_interval (by norm_num) ht hw (b := 2.89) (by norm_num)
      (by norm_num [inter11Bound])
    linarith only [hc,h4,h5,h]
  rcases le_total m 4.1 with hu|hu
  · have hc := inter11_bound_interval (sq_pos_of_pos hp) h1 hw (b := 0.875*m+0.35)
      (by linarith only [hu]) (by linarith only [inter11_bound_mid h hu])
    linarith only [hc,h4,h5]
  have ht : 16.81 ≤ m*x := by linarith only [h1,pow_le_pow_left₀ (by norm_num) hu 2]
  have hc := inter11_bound_interval (by norm_num) ht hw (b := 3.97) le_rfl
    (by norm_num [inter11Bound])
  linarith only [hc,h4,inter11_credit_large hu hx hw hr he]

set_option maxHeartbeats 1000000 in
theorem PriceSolution.inter11_contact_strong (hs : PriceSolution α h p v)
    (ha : 1 < α) (hr : α-1 ≤ 1/24)
    (hu : gaussianM p v 0 ≤ 1.28) (ht : 0 < x)
    (hc : ∀ s ∈ Icc 0 x, deriv (gaussianM p v) s < 1-1/3)
    (hz : secantNumerator (logGap (gaussianJ p v)) (gaussianM p v) (α-1) x = 0) :
    16.15 ≤ logGap (gaussianJ p v) x := by
  by_contra! h18
  let m := gaussianM p v x
  let r := m/gaussianOmega (m-x)
  have he : r*gaussianOmega (m-x) = m := div_mul_cancel₀ _ (gaussianOmega_pos _).ne'
  have hb := sub_pos.mpr ha
  have hp : 0 < m := gaussianM_pos hs.law v _
  have hh := hs.full10_critical ha (hs.full10_window quad10_closed) x ht hz
  have hm : 2.44 ≤ m := (hs.inter11_strong hr ht.le hh.le).le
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
  have hlt := (inter11_bound_log hb hr (mul_pos hp ht)).trans_le hlog
  have hw := inter11_bound_cap (mul_pos hp ht) (hlt.trans h18)
  obtain ⟨_,_,_,hv⟩ := hs.price
  obtain ⟨hr1,hk⟩ := tilt_power_bound hs.law (fun i hi => (hv i hi).1) hs.top
    (x := x) (by linarith only [hm,hy]) rfl he
  rcases le_total m x with hx|hx
  · have hh' := inter11_bound_negative hm hx hw hr1 he
    exact hlt.not_le (hk.trans hh')
  have h5 : m ≤ 5 := by linarith only [hx,hy]
  have h1 := inter11_fisher_gap hs.law hu ht hc
  exact hlt.not_le (h1.trans (inter11_bound_positive hm h5 ht hx))

end Selection
