import Osc9Low
import Osc9Mean

noncomputable section
open MeasureTheory
namespace Selection

def osc9D (m q r : ℝ) := r + m*q - 2*q^2/m

theorem osc9_centre_integral {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {m q r : ℝ} (hm : 0 < m) (hi : Integrable millsL μ) (hj : Integrable millsQ μ)
    (hk : Integrable wr9R μ) (he : ∫ t, millsL t ∂μ = m)
    (hg : ∫ t, millsQ t ∂μ = q) (hh : ∫ t, wr9R t ∂μ = r) (l : ℝ) :
    Integrable (osc9Variation m q (osc9D m q r) l) μ ∧
      ∫ t, osc9Variation m q (osc9D m q r) l t ∂μ = 0 := by
  let b := q+2*q^2/m^2-l
  let c := m-4*q/m
  have h : osc9Variation m q (osc9D m q r) l =
      fun t => (wr9R t - r) + b*(millsL t-m) + c*(millsQ t-q) := by
    ext t
    rw [osc9Variation,osc9_coordinate]
    unfold osc9F osc9D b c
    field_simp
    ring
  rw [h]
  have hr := hk.sub (integrable_const r)
  have hb := (hi.sub (integrable_const m)).const_mul b
  have hc := (hj.sub (integrable_const q)).const_mul c
  refine ⟨(hr.add hb).add hc,?_⟩
  erw [integral_add (hr.add hb) hc,integral_add hr hb,integral_mul_left,integral_mul_left,
    integral_sub hi (integrable_const m),integral_sub hj (integrable_const q),
    integral_sub hk (integrable_const r),he,hg,hh]
  simp

end Selection
