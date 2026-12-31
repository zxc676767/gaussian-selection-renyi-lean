import Inter11Strength
import Inter11Force
import Inter11Negative

noncomputable section
open Real Set Profiles
namespace Selection

variable {n : ℕ} {p v : Fin n → ℝ} {α h x : ℝ}

theorem inter11_fisher_three_quarters (hp : Law p)
    (hu : gaussianM p v 0 ≤ 1.28) (ht : 0 < x)
    (hc : ∀ s ∈ Icc 0 x, deriv (gaussianM p v) s < 1-1/3) :
    logGap (gaussianJ p v) x ≤
      1.28*(0.75*x)+(0.75*x)^2/3+(x-0.75*x)*gaussianM p v x := by
  have h1 : 0 < 0.75*x := by positivity
  have h2 : 0.75*x < x := by linarith only [ht]
  have hh := inter11_fisher_gap hp hu h1 (fun t ht => hc t ⟨ht.1,ht.2.trans h2.le⟩)
  obtain ⟨z,hz,he⟩ := exists_hasDerivAt_eq_slope (logGap (gaussianJ p v)) (gaussianM p v) h2
    (fun t _ => (gaussianLogGap_deriv hp v t).continuousAt.continuousWithinAt)
    (fun t _ => gaussianLogGap_deriv hp v t)
  have hm := (gaussianM_increasing hp v).monotone hz.2.le
  rw [he,div_le_iff₀ (sub_pos.mpr h2)] at hm
  linarith only [hm,hh]

set_option maxHeartbeats 1000000 in
theorem PriceSolution.inter11_contact18 (hs : PriceSolution α h p v)
    (ha : 1 < α) (hr : α-1 ≤ 1/18)
    (hu : gaussianM p v 0 ≤ 1.28) (ht : 0 < x)
    (hc : ∀ s ∈ Icc 0 x, deriv (gaussianM p v) s < 1-1/3)
    (hz : secantNumerator (logGap (gaussianJ p v)) (gaussianM p v) (α-1) x = 0) :
    9.4 ≤ logGap (gaussianJ p v) x := by
  by_contra! h18
  let m := gaussianM p v x
  let r := m/gaussianOmega (m-x)
  have he : r*gaussianOmega (m-x) = m := div_mul_cancel₀ _ (gaussianOmega_pos _).ne'
  have hb := sub_pos.mpr ha
  have hp : 0 < m := gaussianM_pos hs.law v _
  have hh := hs.full10_critical ha (hs.full10_window quad10_closed) x ht hz
  have hm : 2.24 ≤ m := (hs.inter11_force18 hr ht.le hh.le).le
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
  have hlt := (inter11_mid_log hb hr (mul_pos hp ht)).trans_le hlog
  have hw := inter11_mid_cap (mul_pos hp ht) (hlt.trans h18)
  obtain ⟨_,_,_,hv⟩ := hs.price
  obtain ⟨hr1,hk⟩ := tilt_power_bound hs.law (fun i hi => (hv i hi).1) hs.top
    (x := x) (by linarith only [hm,hy]) rfl he
  rcases le_total m x with hx|hx
  · have hh' := inter11_mid_negative hm hx hw hr1 he
    exact hlt.not_le (hk.trans hh')
  have h5 : m ≤ 3.84 := by linarith only [hx,hy]
  have h1 := inter11_fisher_three_quarters hs.law hu ht hc
  exact hlt.not_le (h1.trans (inter11_mid_fifth hm h5 ht hx))

end Selection
