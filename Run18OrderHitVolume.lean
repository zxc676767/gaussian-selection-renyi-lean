import Run18OrderHitForward
import Run18OrderHitBox

/-! Positive area is equivalent to a direct transition at some order increment in the prescribed closed interval. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

open MeasureTheory
variable {x y a b c s t : ℝ} {i j r : ℕ} {E : Set (ℕ × ℕ)}
variable [NeZero n]

def orderhit18A (n : ℕ) (E : Set (ℕ × ℕ)) (a c : ℝ) :=
  (volume (orderhit18Region n E a c)).toReal

omit [NeZero n] in
theorem orderhit18_finite (n : ℕ) (E : Set (ℕ × ℕ)) (a c : ℝ) :
    volume (orderhit18Region n E a c) < ⊤ := by
  have hk : IsCompact (Icc 0 (log n) ×ˢ Icc 0 (log n)) := isCompact_Icc.prod isCompact_Icc
  refine lt_of_le_of_lt (measure_mono ?_) hk.measure_lt_top
  intro z hz
  have hu := orderhit18_subset hz
  exact ⟨Ioo_subset_Icc_self hu.1,Ioo_subset_Icc_self hu.2⟩

theorem orderhit18_positive (ha : 0 < a) :
    0 < orderhit18A n E a c ↔ ∃ b ∈ Icc a c, OrderHit18Transition n E b := by
  rw [orderhit18A,ENNReal.toReal_pos_iff]
  constructor
  · intro h
    exact orderhit18_forward ha (nonempty_of_measure_ne_zero h.1.ne')
  rintro ⟨b,hb,he⟩
  obtain ⟨U,ho,hu,hs⟩ := orderhit18_box (ha.trans_le hb.1) hb he
  exact ⟨(ho.measure_pos volume hu).trans_le (measure_mono hs),orderhit18_finite n E a c⟩

omit [NeZero n] in
theorem orderhit18_anti (n : ℕ) (E : Set (ℕ × ℕ)) (c : ℝ) :
    Antitone (fun a => orderhit18A n E a c) := by
  intro a b hab
  exact ENNReal.toReal_mono (orderhit18_finite n E a c).ne
    (measure_mono (orderhit18_mono hab))

end Selection
