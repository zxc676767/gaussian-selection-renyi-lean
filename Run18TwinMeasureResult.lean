import Run18TwinMeasureBasic
import Run18TwinMeasureSpan

/-! The nested indicator integral recovers an eventually constant one-sided decision exactly. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

open MeasureTheory
variable {x y a b : ℝ} {i j r : ℕ} {s : Set ℝ}

theorem twinmeasure18_result {P : Prop} (hb : 0 < b) (hs : MeasurableSet s)
    (hp : ∃ d > 0, ∀ t ∈ Ioo (0:ℝ) d, t ∈ s ↔ ¬P) :
    0 < twinmeasure18Span b s ↔ P := by
  obtain ⟨d,hd,he⟩ := hp
  rw [twinmeasure18_span hs]
  constructor
  · rintro ⟨x,hx,hv⟩
    by_contra hn
    have hi : Ioo (0:ℝ) (min x d) ⊆ Ioo 0 x ∩ s := by
      intro t ht
      obtain ⟨hx',hd'⟩ := lt_min_iff.mp ht.2
      exact ⟨⟨ht.1,hx'⟩,(he t ⟨ht.1,hd'⟩).mpr hn⟩
    have hz := measure_mono_null hi hv
    rw [Real.volume_Ioo,sub_zero] at hz
    exact (ENNReal.ofReal_pos.mpr (lt_min hx.1 hd)).ne' hz
  intro hP
  obtain ⟨x,hx,hu⟩ := exists_between (lt_min hb hd)
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp hu
  refine ⟨x,⟨hx,h₁⟩,?_⟩
  have hz : Ioo (0:ℝ) x ∩ s = ∅ := by
    apply Set.not_nonempty_iff_eq_empty.mp
    rintro ⟨t,ht,hs'⟩
    exact (he t ⟨ht.1,ht.2.trans h₂⟩).mp hs' hP
  rw [hz,measure_empty]

end Selection
