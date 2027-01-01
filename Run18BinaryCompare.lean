import Run18BinaryValue

/-! A distributional criterion, including the singleton equality case. -/
noncomputable section
open MeasureTheory ProbabilityTheory
namespace Selection

variable {ι : Type*} [Fintype ι] [Nonempty ι]

theorem bin18_weak (a : ι → ℝ) (z : ℝ) :
    (∫ x, max (bin18Q a x - (∫ t, bin18Q a t ∂gaussianReal 0 1) - z) 0
      ∂gaussianReal 0 1) ≤ clip10U z ∧
    (1 < Fintype.card ι →
      (∫ x, max (bin18Q a x - (∫ t, bin18Q a t ∂gaussianReal 0 1) - z) 0
        ∂gaussianReal 0 1) < clip10U z) := by
  rw [←bin18_stop_value]
  cases subsingleton_or_nontrivial ι with
  | inr hn =>
    have hh := bin18_gaussian a z
    exact ⟨hh.le,fun _ => hh⟩
  | inl hs =>
    letI : Unique ι := ⟨⟨Classical.choice (inferInstance : Nonempty ι)⟩,fun _ => Subsingleton.elim _ _⟩
    have he : bin18Q a = fun x => x - a default := by
      funext x
      have h := bin18_eval a x
      rw [bin18CDF,Fintype.prod_unique] at h
      exact eq_sub_iff_add_eq.mpr (gaussianPhi_strict.injective h)
    constructor
    · rw [he,integral_sub bin18_mean.1 (integrable_const _),bin18_mean.2,integral_const]
      simp
    simp

theorem bin18_compare {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω → ℝ} (hx : Integrable X μ) (a : ι → ℝ)
    (hd : ∀ t, (μ {ω | X ω < t}).toReal = ∏ i, gaussianPhi (t+a i)) (z : ℝ) :
    (∫ ω, max (X ω - (∫ u, X u ∂μ) - z) 0 ∂μ) ≤ clip10U z ∧
    (1 < Fintype.card ι → (∫ ω, max (X ω - (∫ u, X u ∂μ) - z) 0 ∂μ) < clip10U z) := by
  have hm := hx.aestronglyMeasurable.aemeasurable
  have hq := (bin18_increase a).monotone.measurable.aemeasurable (μ := gaussianReal 0 1)
  letI := isProbabilityMeasure_map hm
  letI := isProbabilityMeasure_map hq
  have he : μ.map X = (gaussianReal 0 1).map (bin18Q a) := by
    apply bin18_identify
    intro t
    rw [Measure.map_apply_of_aemeasurable hm measurableSet_Iio,
      Measure.map_apply_of_aemeasurable hq measurableSet_Iio]
    exact (hd t).trans (bin18_distribution a t).symm
  have tr {f : ℝ → ℝ} (hf : Measurable f) :
      (∫ ω, f (X ω) ∂μ) = ∫ x, f (bin18Q a x) ∂gaussianReal 0 1 := by
    rw [←integral_map hm hf.aestronglyMeasurable,he,integral_map hq hf.aestronglyMeasurable]
  have hv : (∫ ω, X ω ∂μ) = ∫ x, bin18Q a x ∂gaussianReal 0 1 := tr measurable_id
  rw [hv,tr (f := fun x => max (x - (∫ t, bin18Q a t ∂gaussianReal 0 1) - z) 0)
    (by fun_prop)]
  exact bin18_weak a z

end Selection
