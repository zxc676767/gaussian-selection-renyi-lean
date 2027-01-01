import Run18MixFubini

/-! Two replacements on a product space. Each inner expectation is
compared at a fixed threshold before taking the outer expectation. -/
noncomputable section
open MeasureTheory ProbabilityTheory
namespace Selection

variable {Ω Γ : Type*} [MeasurableSpace Ω] [MeasurableSpace Γ]
  {μ : Measure Ω} {ν : Measure Γ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  {X : Ω → ℝ} {Y : Γ → ℝ}

theorem mix18_first (hx : Integrable X μ) (hy : Integrable Y ν)
    (ho : mix18Order μ X) (t : ℝ) :
    (∫ v, max (X v.1 - Y v.2 - t) 0 ∂μ.prod ν) ≤
      ∫ v, max (v.1 - Y v.2 - t) 0 ∂(gaussianReal 0 1).prod ν := by
  have ha := mix18_int hx hy t
  have hb := mix18_int bin18_mean.1 hy t
  rw [integral_prod_symm _ ha,integral_prod_symm _ hb]
  apply integral_mono ha.integral_prod_right hb.integral_prod_right
  intro y
  simpa only [sub_add_eq_sub_sub] using ho (Y y+t)

theorem mix18_second (hx : Integrable X μ) (hy : Integrable Y ν)
    (hm : (∫ ω, Y ω ∂ν) = 0) (ho : mix18Order ν Y) (t : ℝ) :
    (∫ v, max (X v.1 - Y v.2 - t) 0 ∂μ.prod ν) ≤
      ∫ v, max (X v.1 - v.2 - t) 0 ∂μ.prod (gaussianReal 0 1) := by
  have ha := mix18_int hx hy t
  have hb := mix18_int hx bin18_mean.1 t
  rw [integral_prod _ ha,integral_prod _ hb]
  apply integral_mono ha.integral_prod_left hb.integral_prod_left
  intro x
  have he (u : ℝ) : X x - t - u = X x - u - t := by ring
  have hh := mix18_lower hy hm ho (X x - t)
  simp_rw [he] at hh
  exact hh

theorem mix18_product (hx : Integrable X μ) (hy : Integrable Y ν)
    (hm : (∫ ω, Y ω ∂ν) = 0) (h : mix18Order μ X) (k : mix18Order ν Y) (t : ℝ) :
    (∫ v, max (X v.1 - Y v.2 - t) 0 ∂μ.prod ν) ≤
      ∫ v, max (v.1 - v.2 - t) 0 ∂(gaussianReal 0 1).prod (gaussianReal 0 1) :=
  (mix18_first hx hy h t).trans (mix18_second bin18_mean.1 hy hm k t)

end Selection
