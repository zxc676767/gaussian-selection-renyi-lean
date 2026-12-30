import Cap10Core

noncomputable section
open Set Real MeasureTheory ProbabilityTheory Filter
open scoped Topology
namespace Selection

theorem cap10_bend {x : ℝ} {p f : ℝ → ℝ}
    (hl : ∀ t, (∃ u < t, 0 < p u) → log (p t) = f (osc9Z x t))
    (hf : ConcaveOn ℝ (mix9Domain x p) f) : Cap10Bend x p := by
  intro a b c hab hbc h
  obtain ⟨u,hu,he⟩ := h
  have ha := osc9_zmono x hab
  have hb := osc9_zmono x hbc
  rw [hl a ⟨u,hu,he⟩,hl b ⟨u,hu.trans hab,he⟩,hl c ⟨u,(hu.trans hab).trans hbc,he⟩]
  exact (div_le_div_iff₀ (sub_pos.mpr hb) (sub_pos.mpr ha)).mp
    (hf.slope_anti_adjacent ⟨a,rfl,u,hu,he⟩ ⟨c,rfl,u,(hu.trans hab).trans hbc,he⟩ ha hb)

theorem cap10_convex (x : ℝ) (p : ℝ → ℝ) : Convex ℝ (mix9Domain x p) := by
  suffices OrdConnected (mix9Domain x p) from this.convex
  constructor
  rintro _ ⟨a,rfl,u,hu,hp⟩ _ ⟨b,rfl,_⟩ z hz
  obtain ⟨t,ht,h⟩ := intermediate_value_Icc ((osc9_zmono x).le_iff_le.mp (hz.1.trans hz.2))
    (pg9_Z x).1.continuousOn hz
  exact ⟨t,h,u,hu.trans_le ht.1,hp⟩

theorem cap10_shape {x : ℝ} {p : ℝ → ℝ} (hb : Cap10Bend x p) :
    ∃ f : ℝ → ℝ, (∀ t, (∃ u < t, 0 < p u) → log (p t) = f (osc9Z x t)) ∧
      ConcaveOn ℝ (mix9Domain x p) f := by
  let f := fun z => log (p (Function.invFun (osc9Z x) z))
  have he (t : ℝ) : f (osc9Z x t) = log (p t) := by
    unfold f
    rw [Function.leftInverse_invFun (osc9_zmono x).injective t]
  refine ⟨f,fun t _ => (he t).symm,concaveOn_of_slope_anti_adjacent (cap10_convex x p) ?_⟩
  rintro _ z _ ⟨a,rfl,ha⟩ ⟨c,rfl,_⟩ haz hzc
  obtain ⟨b,_,rfl⟩ := intermediate_value_Icc
    ((osc9_zmono x).lt_iff_lt.mp (haz.trans hzc)).le (pg9_Z x).1.continuousOn
    (show z ∈ Icc (osc9Z x a) (osc9Z x c) from ⟨haz.le,hzc.le⟩)
  rw [he,he,he]
  exact (div_le_div_iff₀ (sub_pos.mpr hzc) (sub_pos.mpr haz)).mpr
    (hb a b c ((osc9_zmono x).lt_iff_lt.mp haz) ((osc9_zmono x).lt_iff_lt.mp hzc) ha)

end Selection
