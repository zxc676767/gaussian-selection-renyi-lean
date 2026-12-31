import Inter11Neg15
import Inter11Pos15

noncomputable section
open Real Set Profiles
namespace Selection

variable {n : ℕ} {p v : Fin n → ℝ} {α h x : ℝ}

set_option maxHeartbeats 1000000 in
theorem PriceSolution.inter11_contact15 (hs : PriceSolution α h p v)
    (ha : 1 < α) (hr : α-1 ≤ 1/15)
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
  have hm : 2 ≤ m := (hs.inter11_force15 hr ht.le hh.le).le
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
  have hlt := (inter11_curve_log hb hr (mul_pos hp ht)).trans_le hlog
  have hw := inter11_curve_cap (mul_pos hp ht) (hlt.trans h15)
  obtain ⟨_,_,_,hv⟩ := hs.price
  obtain ⟨hr1,hk⟩ := tilt_power_bound hs.law (fun i hi => (hv i hi).1) hs.top
    (x := x) (by linarith only [hm,hy]) rfl he
  rcases le_total m x with hx|hx
  · refine hlt.not_le (hk.trans ?_)
    rcases le_total m 2.55 with hh'|hh'
    · exact inter11_negative_small hm hh' hx hw hr1 he
    exact inter11_negative_large hh' hx hw hr1 he
  exact hlt.not_le (inter11_positive15 hs hu ht hc hm hx hw)

end Selection
