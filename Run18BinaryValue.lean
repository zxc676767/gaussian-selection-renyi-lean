import Run18BinaryGaussian
import Run18BinaryLaw
import Clip10IBP

/-! Transfer to the actual maximum and evaluate the normal envelope. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set
namespace Selection

variable {n : ℕ} [NeZero n]

theorem bin18_transfer (a : Fin n → ℝ) {f : ℝ → ℝ} (hf : Measurable f) :
    (∫ x, f (bin18Max a x) ∂gaussianSpace n) =
      ∫ x, f (bin18Q (-a) x) ∂gaussianReal 0 1 := by
  have hm := (bin18_max_int a).aestronglyMeasurable.aemeasurable
  have hq := (bin18_increase (-a)).monotone.measurable.aemeasurable (μ := gaussianReal 0 1)
  rw [← integral_map hm hf.aestronglyMeasurable,bin18_law,
    integral_map hq hf.aestronglyMeasurable]

theorem bin18_stop_value (z : ℝ) :
    (∫ x, max (x-z) 0 ∂gaussianReal 0 1) = clip10U z := by
  simpa only [clip10H,pow_one] using
    (clip10_value z (n := 1) one_ne_zero).trans (clip10_raw_one z)

theorem bin18_max_strict [Nontrivial (Fin n)] (a : Fin n → ℝ) (z : ℝ) :
    (∫ x, max (bin18Max a x - (∫ y, bin18Max a y ∂gaussianSpace n) - z) 0
      ∂gaussianSpace n) < clip10U z := by
  have hm : (∫ y, bin18Max a y ∂gaussianSpace n) =
      ∫ y, bin18Q (-a) y ∂gaussianReal 0 1 := bin18_transfer a measurable_id
  rw [hm,← bin18_stop_value]
  exact (bin18_transfer a (f := fun x => max (x - (∫ y, bin18Q (-a) y ∂gaussianReal 0 1) - z) 0)
    (by fun_prop)).trans_lt (bin18_gaussian (-a) z)

theorem bin18_contact {b : ℝ} (hb : b ∈ Ioo (0:ℝ) 1) :
    ∃ z : ℝ, b*z + clip10U z = bin18G b := by
  obtain ⟨v,hv⟩ := bin18_inverse hb
  refine ⟨-v,?_⟩
  rw [←hv,bin18_profile,clip10U,neg_neg,triad_pdf_even]
  ring

end Selection
