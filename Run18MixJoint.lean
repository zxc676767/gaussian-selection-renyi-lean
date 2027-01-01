import Run18MixProduct
import Run18MixScale

/-! Replacing a joint integral by one on two independent copies. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Real
namespace Selection

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X Y : Ω → ℝ}

theorem mix18_joint (hm : Measurable X) (hn : Measurable Y)
    (hi : IndepFun X Y μ) {f : ℝ × ℝ → ℝ} (hf : Measurable f) :
    (∫ ω, f (X ω,Y ω) ∂μ) = ∫ v, f (X v.1,Y v.2) ∂μ.prod μ := by
  have he := (indepFun_iff_map_prod_eq_prod_map_map hm.aemeasurable hn.aemeasurable).mp hi
  rw [←integral_map (hm.prod_mk hn).aemeasurable hf.aestronglyMeasurable,he,
    Measure.map_prod_map μ μ hm hn,
    integral_map (hm.prod_map hn).aemeasurable hf.aestronglyMeasurable]
  rfl

theorem mix18_independent (hm : Measurable X) (hn : Measurable Y)
    (hi : IndepFun X Y μ) (hx : Integrable X μ) (hy : Integrable Y μ)
    (hy0 : (∫ ω, Y ω ∂μ) = 0) (h : mix18Order μ X) (k : mix18Order μ Y)
    {b : ℝ} (hb : b ∈ Ioo (0:ℝ) 1) :
    ∃ t : ℝ, b*t + (∫ ω, max (X ω - Y ω - t) 0 ∂μ) ≤ √2 * bin18G b := by
  obtain ⟨t,ht⟩ := mix18_contact hb
  have hh := mix18_joint hm hn hi (f := fun v => max (v.1-v.2-t) 0) (by fun_prop)
  refine ⟨t,?_⟩
  rw [←ht,hh]
  exact add_le_add_left (mix18_product hx hy hy0 h k t) _

end Selection
