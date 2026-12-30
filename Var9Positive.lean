import Var9Average
import Mathlib.MeasureTheory.Integral.Prod
noncomputable section
open Real Set Filter MeasureTheory
namespace Selection

variable {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

theorem var9_positive_mix {f : ℝ → ℝ} {x : ℝ} (hc : Continuous f)
    (hi : Integrable (fun t => f t*osc9Z x t) μ)
    (hh : ∀ᵐ u ∂ν, 0 < hinge9B μ f (osc9Z x) u) :
    0 < ∫ t, f t * var9Avg x ν t ∂μ := by
  let F := fun (t u : ℝ) => f t * var9H x u t
  have hb t u : ‖F t u‖ ≤ |f t*osc9Z x t| := by
    unfold F
    rw [norm_mul,Real.norm_eq_abs,abs_mul]
    exact mul_le_mul_of_nonneg_left (var9_bound _ _ _) (abs_nonneg _)
  have cz := (pg9_Z x).1
  have cf : Continuous (Function.uncurry F) := (hc.comp continuous_fst).mul
    (((cz.comp continuous_snd).sub (cz.comp continuous_fst)).max continuous_const)
  have hf t : Integrable (F t) ν :=
    (integrable_const _).mono' (continuous_const.mul (var9_continuous x t)).aestronglyMeasurable
      (Eventually.of_forall (hb t))
  have hp : Integrable (Function.uncurry F) (μ.prod ν) := by
    refine (integrable_prod_iff cf.aestronglyMeasurable).mpr ⟨Eventually.of_forall hf,?_⟩
    apply hi.abs.mono' cf.norm.aestronglyMeasurable.integral_prod_right'
    filter_upwards with t
    change ‖∫ u, ‖F t u‖ ∂ν‖ ≤ |f t * osc9Z x t|
    rw [Real.norm_eq_abs,abs_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    simpa using integral_mono (hf t).norm (integrable_const |f t * osc9Z x t|) (hb t)
  have he : (∫ t, f t * var9Avg x ν t ∂μ) = ∫ u, hinge9B μ f (osc9Z x) u ∂ν := by
    refine Eq.trans ?_ (integral_integral_swap (f := F) hp)
    apply integral_congr_ae
    filter_upwards with t
    exact (integral_mul_left (f t) (fun u => var9H x u t)).symm
  rw [he]
  have hi' : Integrable (hinge9B μ f (osc9Z x)) ν := hp.integral_prod_right
  have hn : 0 ≤ᵐ[ν] hinge9B μ f (osc9Z x) := hh.mono fun _ h => h.le
  refine lt_of_le_of_ne (integral_nonneg_of_ae hn) ?_
  intro h
  obtain ⟨u,hu,hu'⟩ := (hh.and ((integral_eq_zero_iff_of_nonneg_ae hn hi').mp h.symm)).exists
  exact hu.ne' hu'

end Selection
