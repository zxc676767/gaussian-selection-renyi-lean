import Osc9Center
import Osc9Support
import Hinge9Strict

/-! First-variation test in the low-score region for normalized monotone
tilts. The centering identity and the moment threshold are derived. -/
noncomputable section
open Set MeasureTheory
namespace Selection

theorem osc9_localization {x : ℝ} (hx : 0 ≤ x) {p : ℝ → ℝ}
    (hp : Monotone p) (hn : ∀ t, 0 ≤ p t) [IsProbabilityMeasure (osc9Measure x p)]
    {m q r : ℝ} (hi : Integrable (fun t => t) (osc9Measure x p))
    (hl : Integrable millsL (osc9Measure x p))
    (hj : Integrable millsQ (osc9Measure x p)) (hk : Integrable wr9R (osc9Measure x p))
    (he : ∫ t, millsL t ∂osc9Measure x p = m)
    (hg : ∫ t, millsQ t ∂osc9Measure x p = q)
    (hr : ∫ t, wr9R t ∂osc9Measure x p = r)
    (l : ℝ) {F : ℝ → ℝ} (hF : F = osc9Variation m q (osc9D m q r) l)
    (hiz : Integrable (fun u => F u*osc9Z x u) (osc9Measure x p))
    (hiw : Integrable (fun u => F u*gaussianOmega (u-x)) (osc9Measure x p))
    (hh : Osc9Hinges (osc9Measure x p) F (osc9Z x)) :
    (∫ t, F t ∂osc9Measure x p = 0) ∧
    {t : ℝ | F t = 0}.encard ≤ 3 ∧
    (∀ t, (∃ u < t, 0 < p u) → 0 < hinge9B (osc9Measure x p) F (osc9Z x) t) ∧
    ((∫ t, F t*osc9Z x t ∂osc9Measure x p) = 0 →
      ∫ t, F t*gaussianOmega (t-x) ∂osc9Measure x p < 0) := by
  subst F
  have h := osc9_domain x hp
  have h0 := osc9_automatic hi hl hj (osc9_center hx hp hn)
  rw [he,hg] at h0
  obtain ⟨hm,hq⟩ := h0
  obtain ⟨hif,hf⟩ := osc9_centre_integral hm hl hj hk he hg hr l
  refine ⟨hf,?_,?_,fun hz => osc9_low h hm hq _ _ x hif hiz hiw hf hz hh⟩
  · refine le_trans ?_ (tail9_variation_zero hm hq (osc9D m q r) l)
    exact Set.encard_le_encard_of_injOn (f := millsL)
      (fun t ht => ⟨millsL_pos t,ht⟩) millsL_strict.injective.injOn
  intro t ht
  obtain ⟨u,hu,hu'⟩ := ht
  exact hinge9_low hm hq _ _ x h hif hiz hf hh
    ⟨u,hu,fun v hv => hu'.trans_le (hp hv.1.le)⟩

end Selection
