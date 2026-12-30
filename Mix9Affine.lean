import Mix9Split
import Mix9Reverse
import Mix9Line

/-! Localization below the score cap. No sign condition on the first
variation or its hinges is assumed. -/
noncomputable section
open Real Set Filter MeasureTheory
namespace Selection

theorem mix9_affine {x : ℝ} (hx : 0 ≤ x) {p : ℝ → ℝ}
    (hp : Monotone p) (hb : BddAbove (range p)) (hn : ∀ t, 0 ≤ p t)
    [IsProbabilityMeasure (osc9Measure x p)]
    {m q r : ℝ} (he : ∫ t, millsL t ∂osc9Measure x p = m)
    (hg : ∫ t, millsQ t ∂osc9Measure x p = q)
    (hr : ∫ t, wr9R t ∂osc9Measure x p = r)
    (hm : m < 5) {S : Set ℝ} {f : ℝ → ℝ}
    (hf : ConcaveOn ℝ S f) (hc : ContinuousOn f S) (hmf : MonotoneOn f S)
    (hs : ∀ z ∈ S, ∃ t : ℝ, osc9Z x t = z ∧ ∃ u < t, 0 < p u)
    (h : Mix9Win (osc9Measure x p) x S f m q r) :
    ∃ k d : ℝ, 0 ≤ k ∧ ∀ z ∈ S, f z = k*z+d := by
  apply mix9_line hmf
  intro a ha b hbm c hz hab hbc
  refine le_antisymm (hf.slope_anti_adjacent ha hz hab hbc) ?_
  by_contra! hlt
  let A := (f c-f b)/(c-b)
  let D := (f b-f a)/(b-a)-A
  have hD : 0 < D := sub_pos.mpr hlt
  have hA : 0 ≤ A := div_nonneg (sub_nonneg.mpr (hmf
    hbm hz hbc.le)) (sub_pos.mpr hbc).le
  obtain ⟨T,hT⟩ := mix9_select hf hc ha hz hab hbc hD hA
    (by unfold D;linarith) le_rfl
  obtain ⟨ν,H,hν,hv,hH,hh,h1,h2⟩ := hT.split hf hmf x hs
  have hi := var9_mix_rise hx hp hb hn he hg hr hm (h.forward hf hmf) hv
  have hl := h.reverse hf hmf hD hh h1 h2 hH
  obtain ⟨s,⟨hsm,hsg⟩,hs'⟩ := (hi.and hl).exists
  exact (not_lt_of_ge (hs' hsm.le)) hsg

end Selection
