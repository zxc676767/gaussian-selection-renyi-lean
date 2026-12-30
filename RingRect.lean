import RingContour

/-! Explicit rectangular enclosures for images of closed annuli. -/
noncomputable section
open Complex Set Metric
namespace Selection

def ringMap (a b : ℝ) (z : ℂ) : ℂ :=
  (((a+b)/2 : ℝ):ℂ) + (((b-a)/4 : ℝ):ℂ) * (z + z⁻¹)

def ringRect (a b R : ℝ) (x : ℂ) : Prop :=
  |x.re - (a+b)/2| ≤ (b-a)/4*(R+R⁻¹) ∧ |x.im| ≤ (b-a)/4*(R-R⁻¹)

variable {a b R r : ℝ} {z : ℂ}

theorem ring_radius (h : 1 < R) (hl : R⁻¹ ≤ r) (hu : r ≤ R) :
    r+r⁻¹ ≤ R+R⁻¹ ∧ |r-r⁻¹| ≤ R-R⁻¹ := by
  have hp := zero_lt_one.trans h
  have hr := (inv_pos.mpr hp).trans_le hl
  have hil : R⁻¹ ≤ r⁻¹ := by simpa only [one_div] using one_div_le_one_div_of_le hr hu
  have hiu := one_div_le_one_div_of_le (inv_pos.mpr hp) hl
  rw [one_div,one_div,inv_inv] at hiu
  refine ⟨?_,abs_le.mpr ⟨by linarith,by linarith⟩⟩
  apply le_of_mul_le_mul_right _ hr
  have hx := mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hu)
  rw [add_mul,inv_mul_cancel₀ hr.ne']
  nlinarith [inv_mul_cancel₀ hp.ne']

theorem ring_map_im (hz : 0 < ‖z‖) :
    |(z+z⁻¹).im| ≤ |‖z‖ - ‖z‖⁻¹| := by
  rw [add_im,inv_im,normSq_eq_norm_sq]
  have h : |z.im| ≤ ‖z‖ := abs_im_le_abs z
  rw [show z.im + -z.im/‖z‖^2 = z.im*(1-1/‖z‖^2) by ring, abs_mul]
  refine (mul_le_mul_of_nonneg_right h (abs_nonneg _)).trans_eq ?_
  nth_rw 1 [← abs_of_pos hz]
  rw [← abs_mul]
  have hv (x : ℝ) (hx : 0 < x) : x*(1-1/x^2) = x-x⁻¹ := by
    field_simp
    all_goals ring
  rw [hv _ hz]

theorem ring_map_rect (hab : a ≤ b) (hr : 1 < R) (hl : R⁻¹ ≤ ‖z‖) (hu : ‖z‖ ≤ R) :
    ringRect a b R (ringMap a b z) := by
  have hh := ring_radius hr hl hu
  have hn : 0 ≤ (b-a)/4 := by linarith
  have hp : 0 < ‖z‖ := (inv_pos.mpr (zero_lt_one.trans hr)).trans_le hl
  unfold ringRect ringMap
  simp only [add_re,add_im,mul_re,mul_im,ofReal_re,ofReal_im,zero_mul,sub_zero,
    zero_add,add_zero,add_sub_cancel_left,abs_mul,_root_.abs_of_nonneg hn]
  constructor
  · refine mul_le_mul_of_nonneg_left ?_ hn
    have hb : |(z+z⁻¹).re| ≤ ‖z+z⁻¹‖ := abs_re_le_abs _
    rw [add_re] at hb
    refine hb.trans ((norm_add_le z z⁻¹).trans ?_)
    rw [norm_inv]
    exact hh.1
  · exact mul_le_mul_of_nonneg_left ((ring_map_im hp).trans hh.2) hn

theorem ring_map_deriv (a b : ℝ) (hz : z ≠ 0) : DifferentiableAt ℂ (ringMap a b) z := by
  unfold ringMap
  exact (differentiableAt_const _).add ((differentiableAt_const _).mul
    (differentiableAt_id.add (differentiableAt_id.inv hz)))

end Selection
