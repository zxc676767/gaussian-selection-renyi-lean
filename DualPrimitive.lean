import ScoreDeriv
import NormalLogTail

/-! An anchored primitive of the common score obtained by taking
the difference of two log losses before integration. -/
noncomputable section
open MeasureTheory Real Set Filter
namespace Selection

variable {n : ℕ} {p : Fin n → ℝ}

def dualPrimitive (p c : Fin n → ℝ) (y z : ℝ) : ℝ :=
  ∫ t, gaussianK p c t * (normalLoss (t-z) - normalLoss (t-y))

theorem dual_primitive_kernel_deriv (p c : Fin n → ℝ) (t z : ℝ) :
    HasDerivAt (fun u => gaussianK p c t * normalLoss (t-u))
      (gaussianK p c t * gaussianOmega (t-z)) z := by
  have h := (normalLoss_deriv (t-z)).comp z ((hasDerivAt_id' z).const_sub t)
  simpa only [Function.comp_def, mul_neg_one, neg_neg] using h.const_mul (gaussianK p c t)

theorem dual_primitive_bound (p c : Fin n → ℝ) (t : ℝ) {u v : ℝ} (hu : u ≤ v) :
    ‖gaussianK p c t * gaussianOmega (t-u)‖ ≤ gaussianK p c t * gaussianOmega (t-v) := by
  rw [Real.norm_eq_abs, abs_of_pos (gaussianJ_kernel_pos p c u t)]
  have hk : 0 < gaussianK p c t := Finset.prod_pos (fun _ _ => gaussianPhi_pos _)
  exact mul_le_mul_of_nonneg_left
    (gaussianOmega_strictAnti.antitone (sub_le_sub_left hu t)) hk.le

theorem dual_primitive_integrable (hp : Law p) (c : Fin n → ℝ) (y z : ℝ) :
    Integrable (fun t => gaussianK p c t * (normalLoss (t-z) - normalLoss (t-y))) := by
  have hK : Measurable (gaussianK p c) := Finset.measurable_prod
    (f := fun j t => gaussianPhi (t - c j)) _
    (fun _ _ => gaussianPhi_mono.measurable.comp (measurable_id.sub measurable_const))
  have hL : Continuous normalLoss :=
    continuous_iff_continuousAt.mpr fun u => (normalLoss_deriv u).continuousAt
  have h (a : ℝ) : Measurable (fun t => normalLoss (t-a)) :=
    hL.measurable.comp (measurable_id.sub measurable_const)
  apply Integrable.mono' ((gaussianJ_kernel_integrable hp c (max y z)).mul_const ‖z-y‖)
    (hK.mul ((h z).sub (h y))).aestronglyMeasurable
  filter_upwards with t
  rw [mul_sub]
  exact (convex_Iic (max y z)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun u _ => (dual_primitive_kernel_deriv p c t u).hasDerivWithinAt)
    (fun _ hu => dual_primitive_bound p c t hu)
    (mem_Iic.mpr (le_max_left _ _)) (mem_Iic.mpr (le_max_right _ _))

theorem dual_primitive_deriv (hp : Law p) (c : Fin n → ℝ) (y z : ℝ) :
    HasDerivAt (dualPrimitive p c y) (gaussianJ p c z) z := by
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun u t => gaussianK p c t * (normalLoss (t-u) - normalLoss (t-y)))
    (F' := fun u t => gaussianK p c t * gaussianOmega (t-u))
    (bound := fun t => gaussianK p c t * gaussianOmega (t-(z+1)))
    (x₀ := z) (μ := volume) (ε := 1) zero_lt_one
    (Eventually.of_forall fun u => (dual_primitive_integrable hp c y u).aestronglyMeasurable)
    (dual_primitive_integrable hp c y z) (gaussianJ_kernel_integrable hp c z).aestronglyMeasurable
    (ae_of_all _ (fun t u hu => dual_primitive_bound p c t (show u ≤ z+1 by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hu
      linarith [hu.2]))) (gaussianJ_kernel_integrable hp c (z+1))
    (ae_of_all _ fun t u _ => by
      simpa only [mul_sub] using (dual_primitive_kernel_deriv p c t u).sub_const
        (gaussianK p c t * normalLoss (t-y)))
  exact h.2

end Selection

