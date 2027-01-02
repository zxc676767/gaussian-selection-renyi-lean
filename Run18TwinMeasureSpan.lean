import Orbit12Length

/-! An initial interval with zero accumulated exceptional length, for an arbitrary measurable exceptional set. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

open MeasureTheory
variable {x y a b : ℝ} {i j r : ℕ} {s : Set ℝ}

def twinmeasure18Span (b : ℝ) (s : Set ℝ) :=
  orbit12Length {x ∈ Ioo (0:ℝ) b | orbit12Length (Ioo 0 x ∩ s) = 0}

theorem twinmeasure18_zero (hs : MeasurableSet s) (x : ℝ) :
    orbit12Length (Ioo 0 x ∩ s) = 0 ↔ volume (Ioo 0 x ∩ s) = 0 := by
  have ht : volume (Ioo 0 x ∩ s) < ⊤ := by
    apply lt_of_le_of_lt (measure_mono (inter_subset_left : Ioo 0 x ∩ s ⊆ Ioo 0 x))
    rw [Real.volume_Ioo]
    exact ENNReal.ofReal_lt_top
  rw [orbit12_length (measurableSet_Ioo.inter hs),ENNReal.toReal_eq_zero_iff]
  exact or_iff_left ht.ne

theorem twinmeasure18_span (hs : MeasurableSet s) :
    0 < twinmeasure18Span b s ↔
      ∃ x ∈ Ioo (0:ℝ) b, volume (Ioo 0 x ∩ s) = 0 := by
  let S := {x ∈ Ioo (0:ℝ) b | volume (Ioo 0 x ∩ s) = 0}
  have he : twinmeasure18Span b s = orbit12Length S := by
    simp only [twinmeasure18Span,S,twinmeasure18_zero hs]
  have hd {x y : ℝ} (hx : 0 < x) (hy : y ∈ S) (h : x ≤ y) : x ∈ S := by
    refine ⟨⟨hx,h.trans_lt hy.1.2⟩,measure_mono_null ?_ hy.2⟩
    exact fun _ ht => ⟨⟨ht.1.1,ht.1.2.trans_le h⟩,ht.2⟩
  have hc : S.OrdConnected := by
    constructor
    exact fun _ hu _ hv _ hw => hd (hu.1.1.trans_le hw.1) hv hw.2
  rw [he,orbit12_positive_span hc (show S ⊆ Ioo 0 b from fun _ h => h.1)]
  constructor
  · exact fun ⟨x,hx,_⟩ => ⟨x,hx⟩
  rintro ⟨x,hx,hvol⟩
  have h : x ∈ S := ⟨hx,hvol⟩
  obtain ⟨y,hy,hy'⟩ := exists_between hx.1
  exact ⟨y,hd hy h hy'.le,x,h,hy'⟩

end Selection
