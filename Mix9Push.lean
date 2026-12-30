import Var9Average
import Mathlib.MeasureTheory.Integral.IntervalIntegral

/-! The monotone inverse parametrization of Gaussian hinges gives a
probability law with a single strict lower witness on the unit interval. -/
noncomputable section
open MeasureTheory Set Filter
namespace Selection

theorem mix9_push (x : ℝ) {T : ℝ → ℝ} (hT : Antitone T) {S : Set ℝ} {p : ℝ → ℝ}
    (hs : ∀ s, T s ∈ S)
    (he : ∀ z ∈ S, ∃ t : ℝ, osc9Z x t = z ∧ ∃ u < t, 0 < p u) :
    ∃ ν : Measure ℝ, IsProbabilityMeasure ν ∧ (∀ᵐ t ∂ν, ∃ u < t, 0 < p u) ∧
      ∀ t, var9Avg x ν t = ∫ s in (0:ℝ)..1, max (T s-osc9Z x t) 0 := by
  let g : ℝ → ℝ := fun s => (he (T s) (hs s)).choose
  have hg (s : ℝ) : osc9Z x (g s) = T s ∧ ∃ u < g s, 0 < p u :=
    (he (T s) (hs s)).choose_spec
  have ha : Antitone g := by
    intro a b hab
    apply (osc9_zmono x).le_iff_le.mp
    rw [(hg b).1,(hg a).1]
    exact hT hab
  let μ : Measure ℝ := volume.restrict (Ioc (0:ℝ) 1)
  haveI : IsProbabilityMeasure μ := by
    constructor
    simp [μ,Real.volume_Ioc]
  have hm : AEMeasurable g μ := ha.measurable.aemeasurable
  refine ⟨μ.map g,isProbabilityMeasure_map hm,?_,?_⟩
  · obtain ⟨u,hu,hp⟩ := (hg 1).2
    have ht : ∀ᵐ t ∂μ.map g, u < t := by
      apply (ae_map_iff hm (p := fun t => u < t) measurableSet_Ioi).mpr
      exact ae_restrict_of_forall_mem measurableSet_Ioc (fun s hs => hu.trans_le (ha hs.2))
    exact ht.mono fun _ h => ⟨u,h,hp⟩
  intro t
  have hz (s : ℝ) : osc9Z x (g s) = T s := (hg s).1
  rw [var9Avg,integral_map hm (var9_continuous x t).aestronglyMeasurable,
    intervalIntegral.integral_of_le (zero_le_one' ℝ)]
  simp only [var9H,hz,μ]

end Selection
