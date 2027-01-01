import Run18MixDifference
import Run18BinaryValue

/-! Evaluation at a scaled threshold. -/
noncomputable section
open Real MeasureTheory ProbabilityTheory Set
open scoped NNReal
namespace Selection

theorem mix18_scale :
    (gaussianReal 0 1).map (fun x => √2 * x) = gaussianReal 0 2 := by
  rw [gaussianReal_map_const_mul,mul_zero,mul_one]
  congr 1
  ext
  simp

theorem mix18_value (z : ℝ) :
    (∫ v, max (v.1 - v.2 - √2*z) 0
        ∂(gaussianReal 0 1).prod (gaussianReal 0 1)) = √2 * clip10U z := by
  let f : ℝ → ℝ := fun t => max (t - √2*z) 0
  have hf : Measurable f := by unfold f;fun_prop
  have hd : Measurable (fun v : ℝ × ℝ => v.1 - v.2) := by fun_prop
  have hm : Measurable (fun x : ℝ => √2*x) := by fun_prop
  change (∫ v, f (v.1 - v.2) ∂(gaussianReal 0 1).prod (gaussianReal 0 1)) = _
  rw [←integral_map hd.aemeasurable hf.aestronglyMeasurable,mix18_difference,
    ←mix18_scale,integral_map hm.aemeasurable hf.aestronglyMeasurable,
    ←bin18_stop_value,←integral_mul_left]
  apply integral_congr_ae
  filter_upwards with x
  dsimp only [f]
  rw [mul_max_of_nonneg _ _ (Real.sqrt_nonneg _),mul_sub,mul_zero]

theorem mix18_contact {b : ℝ} (hb : b ∈ Ioo (0:ℝ) 1) :
    ∃ t : ℝ, b*t + (∫ v, max (v.1 - v.2 - t) 0
      ∂(gaussianReal 0 1).prod (gaussianReal 0 1)) = √2 * bin18G b := by
  obtain ⟨z,hz⟩ := bin18_contact hb
  refine ⟨√2*z,?_⟩
  rw [mix18_value,←hz]
  ring

end Selection
