import Osc9Floor
import Wr9Fields
import Mathlib.MeasureTheory.Integral.Bochner

noncomputable section
open Set MeasureTheory Real
namespace Selection

theorem osc9_l_affine (t : ℝ) : millsV 0 * t + millsL 0 ≤ millsL t := by
  have hd : Differentiable ℝ millsL := fun x => (millsL_deriv x).differentiableAt
  rcases lt_trichotomy t 0 with h|h|h
  · obtain ⟨v,hv,he⟩ := exists_deriv_eq_slope millsL h hd.continuous.continuousOn hd.differentiableOn
    rw [(millsL_deriv v).deriv,eq_div_iff (sub_pos.mpr h).ne'] at he
    linarith only [he,mul_lt_mul_of_neg_right (wr9_v_increasing hv.2) h]
  · simp [h]
  obtain ⟨v,hv,he⟩ := exists_deriv_eq_slope millsL h hd.continuous.continuousOn hd.differentiableOn
  rw [(millsL_deriv v).deriv,eq_div_iff (sub_pos.mpr h).ne'] at he
  linarith only [he,mul_lt_mul_of_pos_right (wr9_v_increasing hv.1) h]

variable {μ : Measure ℝ} [IsProbabilityMeasure μ]

theorem osc9_l_lower (hi : Integrable (fun t => t) μ)
    (hl : Integrable millsL μ) (hm : 0 ≤ ∫ t, t ∂μ) :
    millsL 0 ≤ ∫ t, millsL t ∂μ := by
  have h : ∫ t, millsV 0 * t + millsL 0 ∂μ ≤ ∫ t, millsL t ∂μ :=
    integral_mono ((hi.const_mul _).add (integrable_const _)) hl osc9_l_affine
  rw [integral_add (hi.const_mul _) (integrable_const _),integral_mul_left,integral_const] at h
  simpa using (le_trans (le_add_of_nonneg_left (mul_nonneg (millsV_pos 0).le hm)) h)

theorem osc9_moments (hl : Integrable millsL μ) (hq : Integrable millsQ μ)
    (hm : millsL 0 ≤ ∫ t, millsL t ∂μ) :
    (2-π/2)*(∫ t, millsL t ∂μ)^2 ≤ ∫ t, millsQ t ∂μ := by
  let x := millsX (∫ t, millsL t ∂μ)
  have he : millsL x = ∫ t, millsL t ∂μ := millsL_x ((millsL_pos 0).trans_le hm)
  have hx : 0 ≤ x := millsL_strict.le_iff_le.mp (hm.trans_eq he.symm)
  have h : ∫ t, millsSlope x * (millsL t - millsL x) ∂μ ≤ ∫ t, millsQ t - millsQ x ∂μ :=
    integral_mono ((hl.sub (integrable_const _)).const_mul _)
      (hq.sub (integrable_const _)) (osc9_tangent x)
  rw [integral_mul_left,integral_sub hl (integrable_const _),integral_sub hq (integrable_const _),
    integral_const,integral_const] at h
  simp [← he] at h
  rw [← he]
  exact (osc9_floor hx).trans (by linarith only [h])

theorem osc9_automatic (hi : Integrable (fun t => t) μ) (hl : Integrable millsL μ)
    (hq : Integrable millsQ μ) (hm : 0 ≤ ∫ t, t ∂μ) :
    0 < ∫ t, millsL t ∂μ ∧ (∫ t, millsL t ∂μ)^2 ≤ 4*(∫ t, millsQ t ∂μ) := by
  have h := osc9_l_lower hi hl hm
  refine ⟨(millsL_pos 0).trans_le h,?_⟩
  have hh : 1/4 ≤ 2-π/2 := by linarith only [Real.pi_lt_d2]
  linarith only [(mul_le_mul_of_nonneg_right hh (sq_nonneg _)).trans (osc9_moments hl hq h)]

end Selection
