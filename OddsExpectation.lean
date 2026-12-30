import Mathlib.Probability.Independence.Basic
import Mathlib.MeasureTheory.Integral.Bochner

/-! Expectations of two scaled scores. Integrability gives a global Lipschitz
estimate. The reciprocal identity uses only symmetry of the joint distribution. -/

noncomputable section
open MeasureTheory ProbabilityTheory

namespace BinaryTest

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X Y : Ω → ℝ}

def pairMean (μ : Measure Ω) (X Y : Ω → ℝ) (t : ℝ) : ℝ :=
  ∫ ω, max (t * X ω) (Y ω) ∂μ

theorem pairMean_zero (hY : ∀ᵐ ω ∂μ, 0 ≤ Y ω) (hm : (∫ ω, Y ω ∂μ) = 1) :
    pairMean μ X Y 0 = 1 := by
  refine (integral_congr_ae ?_).trans hm
  exact hY.mono fun ω hy => by simp only [zero_mul, max_eq_right hy]

theorem pairIntegrable (hX : Integrable X μ) (hY : Integrable Y μ) (t : ℝ) :
    Integrable (fun ω => max (t * X ω) (Y ω)) μ :=
  (hX.const_mul t).sup hY

theorem pairMean_lipschitz (hX : Integrable X μ) (hY : Integrable Y μ) :
    LipschitzWith ⟨∫ ω, |X ω| ∂μ, integral_nonneg fun _ => abs_nonneg _⟩
      (pairMean μ X Y) := by
  apply LipschitzWith.of_dist_le_mul
  intro t s
  rw [Real.dist_eq, Real.dist_eq]
  change |pairMean μ X Y t - pairMean μ X Y s| ≤ (∫ ω, |X ω| ∂μ) * |t - s|
  unfold pairMean
  rw [← integral_sub (pairIntegrable hX hY t) (pairIntegrable hX hY s),
    ← integral_mul_right]
  refine abs_integral_le_integral_abs.trans (integral_mono
    ((pairIntegrable hX hY t).sub (pairIntegrable hX hY s)).abs
    (hX.abs.mul_const _) ?_)
  intro ω
  refine (abs_max_sub_max_le_abs (t * X ω) (s * X ω) (Y ω)).trans ?_
  rw [← sub_mul, abs_mul, mul_comm]

theorem pairMean_continuousAt_zero (hX : Integrable X μ) (hY : Integrable Y μ) :
    ContinuousAt (pairMean μ X Y) 0 :=
  (pairMean_lipschitz hX hY).continuous.continuousAt

theorem pairMean_swap (hX : Measurable X) (hY : Measurable Y)
    (hsym : μ.map (fun ω => (X ω, Y ω)) = μ.map (fun ω => (Y ω, X ω))) (t : ℝ) :
    pairMean μ X Y t = pairMean μ Y X t := by
  let f : ℝ × ℝ → ℝ := fun z => max (t * z.1) z.2
  have hf : Measurable f := (measurable_const.mul measurable_fst).max measurable_snd
  change (∫ ω, f (X ω, Y ω) ∂μ) = ∫ ω, f (Y ω, X ω) ∂μ
  rw [← integral_map (hX.prod_mk hY).aemeasurable hf.aestronglyMeasurable, hsym,
    integral_map (hY.prod_mk hX).aemeasurable hf.aestronglyMeasurable]

theorem pairMean_reciprocal_of_swap (hX : Measurable X) (hY : Measurable Y)
    (hsym : μ.map (fun ω => (X ω, Y ω)) = μ.map (fun ω => (Y ω, X ω))) :
    ∀ t : ℝ, 0 < t → pairMean μ X Y t = t * pairMean μ X Y t⁻¹ := by
  intro t ht
  rw [pairMean_swap hX hY hsym t]
  unfold pairMean
  rw [← integral_mul_left]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
  change max (t * Y ω) (X ω) = t * max (t⁻¹ * X ω) (Y ω)
  rw [mul_max_of_nonneg _ _ ht.le, ← mul_assoc, mul_inv_cancel₀ ht.ne', one_mul, max_comm]

theorem pairMean_reciprocal [IsFiniteMeasure μ] (hX : Measurable X) (hY : Measurable Y)
    (hind : IndepFun X Y μ) (hsame : μ.map X = μ.map Y) :
    ∀ t : ℝ, 0 < t → pairMean μ X Y t = t * pairMean μ X Y t⁻¹ := by
  apply pairMean_reciprocal_of_swap hX hY
  rw [(indepFun_iff_map_prod_eq_prod_map_map hX.aemeasurable hY.aemeasurable).mp hind,
    (indepFun_iff_map_prod_eq_prod_map_map hY.aemeasurable hX.aemeasurable).mp hind.symm, hsame]

end BinaryTest

