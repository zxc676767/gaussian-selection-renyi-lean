import Clip10NN
import Clip10Opt

noncomputable section
open Set Real MeasureTheory ProbabilityTheory Filter
open scoped Topology
namespace Selection

theorem clip10_max_le {f : ℝ → ℝ} (hm : Monotone f) (hf : LipschitzWith 1 f)
    (hz : (∫ t, f t ∂gaussianReal 0 1) = 0) {a : ℝ} (ha : 0 ≤ a)
    (hv : (∫ t, (f t)^2 ∂gaussianReal 0 1) ≤ clip10Var a) :
    (∫ t, (f t)^3 ∂gaussianReal 0 1) ≤ clip10Third a := by
  rcases le_or_gt (∫ t, (f t)^2 ∂gaussianReal 0 1) 0 with h|h
  · exact (clip10_zero (clip10_pg hf) h).trans_le (clip10_third_nn ha)
  obtain ⟨b,hb,_⟩ := clip10_match (mem_Ioo.mpr ⟨h,hv.trans_lt (clip10_var_lt ha)⟩)
  have hab : a ≤ b := le_of_not_gt fun hg => not_le_of_gt (clip10_strict hg) (hb.trans_le hv)
  exact (clip10_max hm hf hz b hb.symm).trans (clip10_third_mono ha (ha.trans hab) hab)

/-- Extremal third moment at fixed variance and on variance sublevels.
All moments here use the standard Gaussian probability measure. -/
theorem lemma140 :
    (∀ v ∈ Ioo (0:ℝ) 1, ∃! a : ℝ,
      Monotone (clip10Y a) ∧ LipschitzWith 1 (clip10Y a) ∧
      (∫ t, clip10Y a t ∂gaussianReal 0 1) = 0 ∧
      (∫ t, (clip10Y a t)^2 ∂gaussianReal 0 1) = v ∧
      ∀ f : ℝ → ℝ, Monotone f → LipschitzWith 1 f →
        (∫ t, f t ∂gaussianReal 0 1) = 0 →
        (∫ t, (f t)^2 ∂gaussianReal 0 1) = v →
        (∫ t, (f t)^3 ∂gaussianReal 0 1) ≤ ∫ t, (clip10Y a t)^3 ∂gaussianReal 0 1) ∧
    (∀ a : ℝ, 0 ≤ a → ∀ f : ℝ → ℝ, Monotone f → LipschitzWith 1 f →
        (∫ t, f t ∂gaussianReal 0 1) = 0 →
        (∫ t, (f t)^2 ∂gaussianReal 0 1) ≤ (∫ t, (clip10Y a t)^2 ∂gaussianReal 0 1) →
        (∫ t, (f t)^3 ∂gaussianReal 0 1) ≤ ∫ t, (clip10Y a t)^3 ∂gaussianReal 0 1) := by
  constructor
  · intro v hv
    obtain ⟨a,he,hu⟩ := clip10_match hv
    refine ⟨a,⟨clip10_mono a,clip10_lipschitz a,clip10_center a,(clip10_square a).trans he,?_⟩,?_⟩
    · intro f hm hf hz hvf
      exact (clip10_max hm hf hz a (hvf.trans he.symm)).trans_eq (clip10_cube a).symm
    intro b hb
    exact hu b ((clip10_square b).symm.trans hb.2.2.2.1)
  intro a ha f hm hf hz hv
  exact (clip10_max_le hm hf hz ha (hv.trans_eq (clip10_square a))).trans_eq (clip10_cube a).symm

end Selection
