import Mathlib.MeasureTheory.Integral.SetIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic

noncomputable section
open Set MeasureTheory Complex
namespace Selection

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]

def cone15Phase (X : Ω → ℝ) (s : Ω) : ℂ := exp ((X s : ℂ)*I)

theorem cone15_integrable {X : Ω → ℝ} (hm : Measurable X) :
    Integrable (cone15Phase X) μ := by
  refine (integrable_const (1:ℝ)).mono' ?_ ?_
  · unfold cone15Phase
    exact (measurable_ofReal.comp hm |>.mul_const I |>.cexp).aestronglyMeasurable
  exact Filter.Eventually.of_forall fun s => (norm_exp_ofReal_mul_I (X s)).le

omit [IsFiniteMeasure μ] in
theorem cone15_norm {X : Ω → ℝ} :
    ‖∫ s, cone15Phase X s ∂μ‖ ≤ ∫ _ : Ω, (1:ℝ) ∂μ := by
  simpa only [cone15Phase,norm_exp_ofReal_mul_I] using
    (norm_integral_le_integral_norm (cone15Phase X) (μ := μ))

theorem cone15_lower {X : Ω → ℝ} (hm : Measurable X)
    (hs : Integrable (fun s => (X s)^2) μ) :
    (∫ _ : Ω, (1:ℝ) ∂μ)-(∫ s, (X s)^2 ∂μ)/2 ≤ ‖∫ s, cone15Phase X s ∂μ‖ := by
  have h := cone15_integrable (μ := μ) hm
  have hc : (∫ s, 1-(X s)^2/2 ∂μ) ≤ ∫ s, RCLike.re (cone15Phase X s) ∂μ := by
    refine integral_mono ((integrable_const _).sub (hs.div_const _)) h.re ?_
    intro s
    change 1-(X s)^2/2 ≤ (exp ((X s:ℂ)*I)).re
    rw [exp_ofReal_mul_I_re]
    exact Real.one_sub_sq_div_two_le_cos
  rw [integral_sub (integrable_const _) (hs.div_const _), integral_div,integral_re h] at hc
  exact hc.trans (Complex.re_le_abs _)

theorem cone15_strict {X : Ω → ℝ} (hm : Measurable X)
    (hs : Integrable (fun s => (X s)^2) μ)
    (hp : 0 < ∫ _ : Ω, (1:ℝ) ∂μ)
    (hv : (∫ s, (X s)^2 ∂μ) ≤ 1.15^2 * ∫ _ : Ω, (1:ℝ) ∂μ) :
    (∫ _ : Ω, (1:ℝ) ∂μ)/3 < ‖∫ s, cone15Phase X s ∂μ‖ ∧
    (∫ s, cone15Phase X s ∂μ) ≠ 0 := by
  have hl : (∫ _ : Ω, (1:ℝ) ∂μ)/3 < ‖∫ s, cone15Phase X s ∂μ‖ := by
    linarith only [cone15_lower hm hs,hv,hp]
  exact ⟨hl,norm_pos_iff.mp ((div_pos hp (by norm_num : (0:ℝ)<3)).trans hl)⟩

end Selection
