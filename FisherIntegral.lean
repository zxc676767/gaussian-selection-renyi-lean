import Mathlib.MeasureTheory.Integral.SetIntegral
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.Convex.Function

/-! A positive tail with a stronger pointwise convexity estimate gives
a strictly positive quadratic correction after integration. -/
noncomputable section
open MeasureTheory Set
namespace Selection

theorem fisher_integral {F : ℝ → ℝ → ℝ} {x R : ℝ}
    (hi : ∀ u, Integrable (fun t => F t u)) (hp : ∀ t, 0 < F t x)
    (hc : ∀ t b, (b = 0 ∨ (b = F t x ∧ R ≤ t)) →
      ConvexOn ℝ (Ici x) (fun u => F t u - (u-x)^2/2 * b)) :
    ∃ A : ℝ, 0 < A ∧ ConvexOn ℝ (Ici x)
      (fun u => (∫ t, F t u) - (u-x)^2/2 * A) := by
  let B := (Ioi R).indicator (fun t => F t x)
  have hB : Integrable B := (hi x).indicator measurableSet_Ioi
  have hBt (t : ℝ) : B t = 0 ∨ (B t = F t x ∧ R ≤ t) := by
    by_cases h : t ∈ Ioi R
    · exact Or.inr ⟨indicator_of_mem h _, le_of_lt h⟩
    exact Or.inl (indicator_of_not_mem h _)
  refine ⟨∫ t, B t, ?_, convex_Ici _, ?_⟩
  · have hn : 0 ≤ B := by
      intro t
      rcases hBt t with h|⟨h,_⟩
      · exact h.ge
      exact (hp t).le.trans_eq h.symm
    apply (integral_pos_iff_support_of_nonneg hn hB).mpr
    have hs : Ioi R ⊆ Function.support B := by
      intro t ht
      change B t ≠ 0
      rw [show B t = F t x from indicator_of_mem ht _]
      exact (hp t).ne'
    apply lt_of_lt_of_le _ (measure_mono hs)
    rw [Real.volume_Ioi]
    exact ENNReal.zero_lt_top
  intro u hu v hv a b ha hb hab
  let G := fun (w t : ℝ) => F t w - (w-x)^2/2 * B t
  have hG (w : ℝ) : Integrable (G w) := (hi w).sub (hB.const_mul _)
  have hI (w : ℝ) : (∫ t, G w t) = (∫ t, F t w) - (w-x)^2/2 * (∫ t, B t) := by
    unfold G
    rw [integral_sub (hi w) (hB.const_mul _), integral_mul_left]
  simp only [smul_eq_mul]
  rw [← hI, ← hI, ← hI, ← integral_mul_left, ← integral_mul_left,
    ← integral_add ((hG u).const_mul a) ((hG v).const_mul b)]
  apply integral_mono (hG _) (((hG u).const_mul a).add ((hG v).const_mul b))
  intro t
  exact (hc t (B t) (hBt t)).2 hu hv ha hb hab

end Selection
