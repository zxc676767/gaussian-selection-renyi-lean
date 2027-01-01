import Run18MixSquare

/-! Convolution at variance two, by nonnegative Fubini. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Function
open scoped NNReal ENNReal
namespace Selection

theorem mix18_slice (s : Set ℝ) (hs : MeasurableSet s) (y : ℝ) :
    gaussianReal 0 1 ((fun x => x-y) ⁻¹' s) =
      ∫⁻ x in s, gaussianPDF 0 1 (x+y) := by
  have hm : Measurable (fun x : ℝ => x + -y) := by fun_prop
  simp only [sub_eq_add_neg]
  rw [← Measure.map_apply hm hs,gaussianReal_map_add_const,
    gaussianReal_apply _ one_ne_zero]
  simp only [gaussianPDF,gaussianPDFReal_add,sub_eq_add_neg]

theorem mix18_difference :
    ((gaussianReal 0 1).prod (gaussianReal 0 1)).map (fun v => v.1 - v.2) =
      gaussianReal 0 2 := by
  ext s hs
  have hm : Measurable (fun v : ℝ × ℝ => v.1 - v.2) := by fun_prop
  rw [Measure.map_apply hm hs,Measure.prod_apply_symm (hs.preimage hm)]
  change (∫⁻ y, gaussianReal 0 1 ((fun x => x-y) ⁻¹' s) ∂gaussianReal 0 1) = _
  simp_rw [mix18_slice s hs]
  have ha : Measurable (uncurry fun y x : ℝ => gaussianPDF 0 1 (x+y)) :=
    (measurable_gaussianPDF _ _).comp (measurable_snd.add measurable_fst)
  rw [gaussianReal_of_var_ne_zero _ one_ne_zero,
    lintegral_withDensity_eq_lintegral_mul _ (measurable_gaussianPDF _ _)
      (ha.lintegral_prod_right (ν := volume.restrict s))]
  simp only [Pi.mul_apply]
  have he (y : ℝ) : gaussianPDF 0 1 y * (∫⁻ x in s, gaussianPDF 0 1 (x+y)) =
      ∫⁻ x in s, gaussianPDF 0 1 y * gaussianPDF 0 1 (x+y) :=
    (lintegral_const_mul _ ((measurable_gaussianPDF _ _).comp
      (measurable_id.add_const y))).symm
  simp_rw [he]
  have hb : Measurable (uncurry fun y x : ℝ =>
      gaussianPDF 0 1 y * gaussianPDF 0 1 (x+y)) :=
    ((measurable_gaussianPDF _ _).comp measurable_fst).mul ha
  rw [lintegral_lintegral_swap hb.aemeasurable,gaussianReal_apply _ (by norm_num : (2:ℝ≥0) ≠ 0)]
  simp_rw [mix18_density]

end Selection
