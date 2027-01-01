import Orbit12Length

/-! A clipped inversion counts ordered pairs with a weak drop to
a value strictly below the threshold. Its area detects even an
isolated equality of two heights on the boundary of a sublevel. -/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology
namespace Selection


def valley18Patch (f : ℝ → ℝ) (W t : ℝ) : Set (ℝ × ℝ) :=
  {p | 0 ≤ p.1 ∧ p.1 < p.2 ∧ p.2 ≤ W ∧ f p.2 < t ∧ f p.2 ≤ f p.1}

def valley18Area (f : ℝ → ℝ) (W t : ℝ) : ℝ :=
  (volume (valley18Patch f W t)).toReal

variable {a b W t : ℝ} {f : ℝ → ℝ}

theorem valley18_area :
    0 < valley18Area f W t ↔ 0 < volume (valley18Patch f W t) := by
  have hs : valley18Patch f W t ⊆ Icc (0:ℝ) W ×ˢ Icc (0:ℝ) W := by
    rintro ⟨x,y⟩ ⟨hx,hxy,hy,_,_⟩
    exact ⟨⟨hx,hxy.le.trans hy⟩,⟨hx.trans hxy.le,hy⟩⟩
  rw [valley18Area,ENNReal.toReal_pos_iff]
  exact and_iff_left (lt_of_le_of_lt (measure_mono hs)
    (isCompact_Icc.prod isCompact_Icc).measure_lt_top)

theorem valley18_open (hab : a < b) (hf : ContinuousOn f (Icc a b))
    (h : ∃ x ∈ Icc a b, t < f x) :
    IsOpen {x ∈ Ioo a b | t < f x} ∧ {x ∈ Ioo a b | t < f x}.Nonempty := by
  have ho : IsOpen {x ∈ Ioo a b | t < f x} := by
    apply isOpen_iff_mem_nhds.mpr
    rintro x ⟨hx,ht⟩
    have hc := hf.continuousAt (Icc_mem_nhds hx.1 hx.2)
    exact inter_mem (isOpen_Ioo.mem_nhds hx) (hc.eventually (lt_mem_nhds ht))
  have hp := (orbit12_strict_span hab hf).mpr h
  exact ⟨ho,nonempty_of_measure_ne_zero
    ((orbit12_length_pos ho.measurableSet (show {x ∈ Ioo a b | t < f x} ⊆ Ioo a b
      from fun _ hx => hx.1)).mp hp).ne'⟩

end Selection
