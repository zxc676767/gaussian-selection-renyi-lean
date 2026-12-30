import MaxCDF
import DualPrimitive

/-! A global separable upper bound on the change in the Gaussian
support function. Only log z ≤ z-1 is needed at the CDF level. -/
noncomputable section
open Real MeasureTheory
namespace Selection
variable {n : ℕ}

theorem dual_log_product (p c : Fin n → ℝ) (t : ℝ) :
    ∑ i ∈ positiveSupport p, normalLoss (t-c i) = -log (gaussianK p c t) := by
  unfold normalLoss gaussianK
  rw [Finset.sum_neg_distrib, Real.log_prod (positiveSupport p)
    (fun j => gaussianPhi (t-c j)) (fun _ _ => (gaussianPhi_pos _).ne')]

theorem dual_point (p c d : Fin n → ℝ) (t : ℝ) :
    gaussianK p c t - gaussianK p d t ≤
      ∑ i ∈ positiveSupport p, gaussianK p c t *
        (normalLoss (t-d i) - normalLoss (t-c i)) := by
  rw [← Finset.mul_sum, Finset.sum_sub_distrib,dual_log_product,dual_log_product]
  have hc : 0 < gaussianK p c t := Finset.prod_pos fun _ _ => gaussianPhi_pos _
  have hd : 0 < gaussianK p d t := Finset.prod_pos fun _ _ => gaussianPhi_pos _
  have he := log_le_sub_one_of_pos (div_pos hd hc)
  rw [log_div hd.ne' hc.ne'] at he
  have hh := mul_le_mul_of_nonneg_left he hc.le
  rw [mul_sub, mul_sub, mul_div_cancel₀ _ hc.ne'] at hh
  linarith

theorem dual_integral_bound {p : Fin n → ℝ} (hp : Law p) (c d : Fin n → ℝ)
    (h : Integrable (fun t => gaussianK p c t - gaussianK p d t)) :
    (∫ t, gaussianK p c t - gaussianK p d t) ≤
      ∑ i ∈ positiveSupport p, dualPrimitive p c (c i) (d i) := by
  let f := fun i t => gaussianK p c t * (normalLoss (t-d i) - normalLoss (t-c i))
  have hi (i : Fin n) (_ : i ∈ positiveSupport p) : Integrable (f i) :=
    dual_primitive_integrable hp c (c i) (d i)
  have he := integral_mono h (integrable_finset_sum _ hi) (dual_point p c d)
  rw [integral_finset_sum _ hi] at he
  exact he

end Selection
