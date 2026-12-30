import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Centering and reflection of odd moments for Lemma 9. The centered
integrability statements use only absolute moments, and remain valid
for signed densities. -/
noncomputable section
open MeasureTheory Set
namespace Selection

theorem skew_reflect {f : ℝ → ℝ} {m : ℝ} (k : ℕ) (hk : Odd k)
    (h : Integrable (fun x => (x-m)^k*f x)) :
    IntegrableOn (fun z => z^k*(f (m+z)-f (m-z))) (Set.Ioi 0) ∧
    (∫ z in Set.Ioi (0:ℝ), z^k*(f (m+z)-f (m-z))) = ∫ x, (x-m)^k*f x := by
  let g := fun z : ℝ => (m + z - m)^k * f (m + z)
  have hg : Integrable g := h.comp_add_left m
  have hgn : Integrable (fun z => g (-z)) := hg.comp_neg
  have he : (fun z => z^k*(f (m+z)-f (m-z))) = (fun z => g z + g (-z)) := by
    ext z
    simp only [g, add_sub_cancel_left, hk.neg_pow]
    simp only [sub_eq_add_neg, neg_mul, mul_neg, mul_add]
  rw [he]
  refine ⟨(hg.add hgn).integrableOn, ?_⟩
  rw [integral_add hg.integrableOn hgn.integrableOn, integral_comp_neg_Ioi 0 g, neg_zero,
    add_comm, ← compl_Iic, integral_add_compl measurableSet_Iic hg]
  exact integral_add_left_eq_self (fun x => (x-m)^k*f x) m

theorem skew_abs_cube_bound (x m : ℝ) :
    |x - m|^3 ≤ 4 * (|x|^3 + |m|^3) := by
  have hs := abs_sub x m
  apply (pow_le_pow_left₀ (abs_nonneg _) hs 3).trans
  linarith [mul_nonneg (add_nonneg (abs_nonneg x) (abs_nonneg m))
    (sq_nonneg (|x| - |m|))]


theorem skew_cube_integrable {f : ℝ → ℝ} (hf : Integrable f)
    (h3 : Integrable (fun x => |x|^3 * f x)) (m : ℝ) :
    Integrable (fun x => (x-m)^3 * f x) := by
  have h := (h3.norm.add (hf.norm.const_mul (|m|^3))).const_mul 4
  apply h.mono'
  · have hc : Continuous (fun x : ℝ => (x-m)^3) := (continuous_id.sub continuous_const).pow 3
    exact hc.aestronglyMeasurable.mul hf.aestronglyMeasurable
  filter_upwards with x
  simp only [Pi.add_apply, Real.norm_eq_abs, abs_mul, abs_pow, abs_abs]
  linarith [mul_le_mul_of_nonneg_right (skew_abs_cube_bound x m) (abs_nonneg (f x))]

theorem skew_first_integrable {f : ℝ → ℝ} (hf : Integrable f)
    (h3 : Integrable (fun x => |x|^3 * f x)) :
    Integrable (fun x => x * f x) := by
  apply (hf.norm.add h3.norm).mono'
  · exact continuous_id.aestronglyMeasurable.mul hf.aestronglyMeasurable
  filter_upwards with x
  simp only [Pi.add_apply, Real.norm_eq_abs, abs_mul, abs_pow, abs_abs]
  have h : |x| ≤ 1 + |x|^3 := by
    linarith [sq_nonneg (|x| - 1), mul_nonneg (abs_nonneg x) (sq_nonneg (|x|-1)),
      mul_nonneg (abs_nonneg x) (abs_nonneg x)]
  linarith [mul_le_mul_of_nonneg_right h (abs_nonneg (f x))]

end Selection
