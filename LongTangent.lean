import ScoreDerivMean
import MillsSqrt
import GaussianSlope

noncomputable section
open Real MeasureTheory Set Filter
open scoped Topology
namespace Selection
variable {n : ℕ} {p : Fin n → ℝ}

theorem long_omega_tangent (a b : ℝ) :
    gaussianOmega a + deriv gaussianOmega a * (b-a) ≤ gaussianOmega b := by
  have hd := (gaussianOmega_deriv a).differentiableAt.hasDerivAt
  have hc : ConvexOn ℝ univ gaussianOmega :=
    (strictConvexOn_of_deriv2_pos convex_univ
      (fun t _ => (gaussianOmega_deriv t).continuousAt.continuousWithinAt)
      (fun t _ => gaussianOmega_second_pos t)).convexOn
  rcases lt_trichotomy a b with h|h|h
  · have hs := hc.le_slope_of_hasDerivAt (mem_univ a) (mem_univ b) h hd
    rw [slope_def_field] at hs
    exact le_sub_iff_add_le'.mp ((le_div_iff₀ (sub_pos.mpr h)).mp hs)
  · simp [h]
  · have hs := hc.slope_le_of_hasDerivAt (mem_univ b) (mem_univ a) h hd
    rw [slope_def_field] at hs
    linarith [(div_le_iff₀ (sub_pos.mpr h)).mp hs]

theorem reverse_sum_tangent (p v : Fin n → ℝ) (y : ℝ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ t, gaussianReverseSum p v y ≤
      gaussianReverseSum p v t + B*(t-y) := by
  refine ⟨∑ i ∈ positiveSupport p, -deriv gaussianOmega (y-v i),
    Finset.sum_nonneg fun _ _ => (neg_pos.mpr (gaussianOmega_deriv_range _).2).le, ?_⟩
  intro t
  unfold gaussianReverseSum
  rw [Finset.sum_mul, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  linarith [long_omega_tangent (y-v i) (t-v i)]


theorem long_omega_shift (t y m : ℝ) {u : ℝ} (hu : 0 < u) :
    (t-(m+y))*gaussianOmega (t-y) ≤
     (gaussianOmega (t-(y+u)) - gaussianOmega (t-y))/u - m*gaussianOmega (t-y) := by
  have ht := long_omega_tangent (t-y) (t-(y+u))
  rw [(gaussianOmega_deriv _).deriv] at ht
  rw [le_sub_iff_add_le,le_div_iff₀ hu]
  linarith [mul_pos hu (sq_pos_of_pos (gaussianOmega_pos (t-y)))]

theorem long_kernel_order (p v : Fin n → ℝ) {y B m u : ℝ} (hu : 0 < u) (hB : 0 ≤ B)
    (hs : ∀ t, gaussianReverseSum p v (m+y) ≤ gaussianReverseSum p v t + B*(t-(m+y)))
    (t : ℝ) :
    (gaussianReverseSum p v (m+y)+B*m) * (gaussianK p v t * gaussianOmega (t-y)) ≤
    gaussianK p v t * gaussianOmega (t-y) * gaussianReverseSum p v t +
    B * ((gaussianK p v t * gaussianOmega (t-(y+u)) -
      gaussianK p v t * gaussianOmega (t-y))/u) := by
  have h₁ := mul_le_mul_of_nonneg_right (hs t) (gaussianJ_kernel_pos p v y t).le
  have hK : 0 ≤ gaussianK p v t := Finset.prod_nonneg fun _ _ => (gaussianPhi_pos _).le
  have h₂ := mul_le_mul_of_nonneg_left (long_omega_shift t y m hu) (mul_nonneg hB hK)
  simp only [div_eq_mul_inv] at h₂ ⊢
  linarith only [h₁,h₂]

end Selection
