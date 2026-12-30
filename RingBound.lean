import RingStep

/-! Bounds for the two geometric remainders. -/
noncomputable section
open Complex Metric
namespace Selection
variable {R A : ℝ} {F : ℂ → ℂ} {w : ℂ}

theorem ring_tail_bound {r d C : ℝ} (hr : 0 ≤ r) (hd : 0 < d)
    (hg : ∀ z ∈ sphere (0:ℂ) r, d ≤ ‖z-w‖ ∧ ‖F z‖ ≤ C) :
    ‖ringPot r F w‖ ≤ r * (d⁻¹*C) := by
  unfold ringPot ringMean
  refine circleIntegral.norm_two_pi_i_inv_smul_integral_le_of_norm_le_const
    (f := fun z => (z-w)⁻¹ * F z) hr ?_
  intro z hz
  rw [norm_mul,norm_inv]
  exact mul_le_mul (by simpa only [one_div] using one_div_le_one_div_of_le hd (hg z hz).1) (hg z hz).2 (norm_nonneg _) (by positivity)

theorem RingAnalytic.outer (hf : RingAnalytic R A F) (hw : ‖w‖ = 1) (n : ℕ) :
    ‖ringPot R (ringOut F (n+1)) w‖ ≤ A/R^n/(R-1) := by
  have hr := zero_lt_one.trans hf.gt
  have hd := sub_pos.mpr hf.gt
  refine (ring_tail_bound hr.le hd (C := A/R^(n+1)) ?_).trans_eq ?_
  · intro z hz
    have he := ring_sphere_norm hz
    constructor
    · simpa only [he,hw] using norm_sub_norm_le z w
    · rw [ringOut,norm_div,norm_pow,he]
      exact div_le_div_of_nonneg_right (hf.bound z (Or.inl he)) (by positivity)
  · rw [pow_succ]
    field_simp
    ring

theorem RingAnalytic.inner (hf : RingAnalytic R A F) (hw : ‖w‖ = 1) (n : ℕ) :
    ‖ringPot R⁻¹ (ringIn F n) w‖ ≤ A/R^n/(R-1) := by
  have hr := zero_lt_one.trans hf.gt
  have hd := sub_pos.mpr (ring_inv_lt hf.gt)
  refine (ring_tail_bound (inv_pos.mpr hr).le hd (C := R⁻¹^n*A) ?_).trans_eq ?_
  · intro z hz
    have he := ring_sphere_norm hz
    constructor
    · rw [norm_sub_rev]
      simpa only [he,hw] using norm_sub_norm_le w z
    · rw [ringIn,norm_mul,norm_pow,he]
      exact mul_le_mul_of_nonneg_left (hf.bound z (Or.inr he)) (by positivity)
  · have hm := sub_pos.mpr hf.gt
    rw [inv_pow,show 1-R⁻¹ = (R-1)/R by field_simp]
    field_simp
    all_goals first | exact Or.inl trivial | ring1 | (ring_nf; simp)

theorem RingAnalytic.bound_error (hf : RingAnalytic R A F) (hw : ‖w‖ = 1) (n : ℕ) :
    ‖F w - ringPoly R F n w‖ ≤ 2*A/R^n/(R-1) := by
  rw [hf.expansion hw]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul,norm_mul,norm_pow,norm_pow,norm_inv,hw,inv_one,one_pow,one_pow,one_mul,one_mul]
  exact (add_le_add (hf.outer hw n) (hf.inner hw n)).trans_eq (by ring)

end Selection
