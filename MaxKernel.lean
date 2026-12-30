import MaxCDF

noncomputable section
open MeasureTheory Real Set
namespace Selection
variable {n : ℕ} {p : Fin n → ℝ}

def maxKernel (hp : Law p) (v : Fin n → ℝ) (y t : ℝ) (x : Fin n → ℝ) :=
  if supportMax hp v x < t then gaussianOmega (t-y) else 0

theorem maxKernel_slice (hp : Law p) (v : Fin n → ℝ) (y t : ℝ) :
    (∫ x, maxKernel hp v y t x ∂gaussianSpace n) = gaussianK p v t * gaussianOmega (t-y) := by
  let S := {x | supportMax hp v x < t}
  have he : maxKernel hp v y t = S.indicator (fun _ => gaussianOmega (t-y)) := by
    funext x
    simp only [maxKernel, indicator, S, mem_setOf_eq]
  rw [he, integral_indicator (measurableSet_lt (supportMax_meas hp v) measurable_const),
    setIntegral_const, smul_eq_mul, ← supportMax_cdf hp]

theorem maxKernel_integrable (hp : Law p) (v : Fin n → ℝ) (y : ℝ) :
    Integrable (Function.uncurry (maxKernel hp v y)) (volume.prod (gaussianSpace n)) := by
  have ho : Continuous gaussianOmega := continuous_iff_continuousAt.mpr fun x =>
    (gaussianOmega_deriv x).continuousAt
  have hf : Measurable (Function.uncurry (maxKernel hp v y)) := by
    exact Measurable.ite (measurableSet_lt ((supportMax_meas hp v).comp measurable_snd)
      measurable_fst) (ho.measurable.comp (measurable_fst.sub measurable_const)) measurable_const
  apply (integrable_prod_iff hf.aestronglyMeasurable).mpr
  constructor
  · filter_upwards with t
    exact (integrable_const (gaussianOmega (t-y))).indicator
      (measurableSet_lt (supportMax_meas hp v) (measurable_const (a := t)))
  apply (gaussianJ_kernel_integrable hp v y).congr
  filter_upwards with t
  rw [← maxKernel_slice hp v y t]
  apply integral_congr_ae
  filter_upwards with x
  change maxKernel hp v y t x = ‖maxKernel hp v y t x‖
  rw [Real.norm_eq_abs, abs_of_nonneg]
  unfold maxKernel
  split
  · exact (gaussianOmega_pos _).le
  exact le_rfl

end Selection
