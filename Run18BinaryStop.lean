import Run18BinaryTail

/-! A mean-preserving strict contraction reduces every stop-loss
expectation when the two source tails have positive measure. -/
noncomputable section
open MeasureTheory Set
namespace Selection

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {f : ℝ → ℝ} {z : ℝ}

theorem bin18_put_call (hf : Integrable f μ) (z : ℝ) :
    (∫ x, max (f x-z) 0 ∂μ) =
      (∫ x, f x ∂μ) - z + ∫ x, max (z-f x) 0 ∂μ := by
  have hi : Integrable (fun x => f x-z) μ := hf.sub (integrable_const z)
  have hj : Integrable (fun x => max (z-f x) 0) μ := ((integrable_const z).sub hf).pos_part
  have he (x : ℝ) : max (f x-z) 0 = (f x-z) + max (z-f x) 0 := by
    rcases le_total (f x) z with h|h
    · rw [max_eq_right (sub_nonpos.mpr h),max_eq_left (sub_nonneg.mpr h)]
      ring
    rw [max_eq_left (sub_nonneg.mpr h),max_eq_right (sub_nonpos.mpr h),add_zero]
  simp_rw [he]
  rw [integral_add hi hj,integral_sub hf (integrable_const _),integral_const]
  simp

theorem bin18_stop (hi : Integrable (fun x : ℝ => x) μ) (hf : Integrable f μ)
    (he : (∫ x, f x ∂μ) = ∫ x, x ∂μ)
    (hm : Monotone f) (ha : StrictAnti (fun x => f x-x))
    (hu : 0 < μ (Ioi z)) (hl : 0 < μ (Iio z)) :
    (∫ x, max (f x-z) 0 ∂μ) < ∫ x, max (x-z) 0 ∂μ := by
  rcases le_total (f z) z with h|h
  · exact bin18_integral (hf.sub (integrable_const z)).pos_part
      (hi.sub (integrable_const z)).pos_part (fun x => (bin18_upper_pt hm ha h x).1)
      (fun x hx => (bin18_upper_pt hm ha h x).2 hx) hu
  rw [bin18_put_call hf,bin18_put_call hi,he]
  exact add_lt_add_left (bin18_integral ((integrable_const z).sub hf).pos_part
    ((integrable_const z).sub hi).pos_part (fun x => (bin18_lower_pt hm ha h x).1)
    (fun x hx => (bin18_lower_pt hm ha h x).2 hx) hl) _

end Selection
