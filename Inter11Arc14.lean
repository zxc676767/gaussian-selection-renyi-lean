import Inter11Force14
import Inter11Mid14
import Inter11Pos14
import Inter11Arc15

noncomputable section
open Real Set Profiles
namespace Selection

variable {n : ℕ} {p v : Fin n → ℝ} {α h x : ℝ}

set_option maxHeartbeats 1000000 in
theorem PriceSolution.inter11_contact14 (hs : PriceSolution α h p v)
    (ha : 1 < α) (hr : α-1 ≤ 1/14)
    (hu : gaussianM p v 0 ≤ 1.28) (ht : 0 < x)
    (hc : ∀ s ∈ Icc 0 x, deriv (gaussianM p v) s < 1-1/3)
    (hz : secantNumerator (logGap (gaussianJ p v)) (gaussianM p v) (α-1) x = 0) :
    7 ≤ logGap (gaussianJ p v) x := by
  by_contra! h15
  let m := gaussianM p v x
  let r := m/gaussianOmega (m-x)
  have he : r*gaussianOmega (m-x) = m := div_mul_cancel₀ _ (gaussianOmega_pos _).ne'
  have hb := sub_pos.mpr ha
  have hp : 0 < m := gaussianM_pos hs.law v _
  have hh := hs.full10_critical ha (hs.full10_window quad10_closed) x ht hz
  have hm : 2 ≤ m := (hs.inter11_force14 hr ht.le hh.le).le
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
  obtain ⟨_,_,_,hv⟩ := hs.price
  obtain ⟨hr1,hk⟩ := tilt_power_bound hs.law (fun i hi => (hv i hi).1) hs.top
    (x := x) (by linarith only [hm,hy]) rfl he
  rcases le_total (m*x) 3.5 with h3|h3
  · have hx : x ≤ m := by
      linarith only [hm,h3,mul_le_mul_of_nonneg_right hm ht.le]
    have hp' := (hs.inter11_positive_arc hu ht hc hm hx le_rfl
      (by norm_num)).trans (inter11_below14 hm ht h3)
    have hh' := (inter11_log14 hb hr (mul_pos hp ht)).trans_le hlog
    rw [← mul_assoc 28 m x] at hh'
    exact hh'.not_le (hp'.trans (le_add_of_nonneg_right (by positivity)))
  rcases le_total (m*x) 7.2 with h7|h7
  · have hlt := (inter11_log14_mid hb hr (mul_pos hp ht) h3).trans_le hlog
    rcases le_total m x with hx|hx
    · refine hlt.not_le (hk.trans ?_)
      rcases le_total m 2.55 with hh'|hh'
      · exact inter11_mid14_small hm hh' hx h7 hr1 he
      exact inter11_mid14_large hh' hx h7 hr1 he
    exact hlt.not_le (inter11_positive14 hs hu ht hc hm hx h7)
  have hlt := (inter11_log14_far hb hr (mul_pos hp ht) h7).trans_le hlog
  have hw := inter11_curve_cap (mul_pos hp ht) (hlt.trans h15)
  rcases le_total m x with hx|hx
  · refine hlt.not_le (hk.trans ?_)
    rcases le_total m 2.55 with hh'|hh'
    · exact inter11_negative_small hm hh' hx hw hr1 he
    exact inter11_negative_large hh' hx hw hr1 he
  exact hlt.not_le (inter11_positive15 hs hu ht hc hm hx hw)

end Selection
