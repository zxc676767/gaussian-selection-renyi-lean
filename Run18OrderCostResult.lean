import Run18OrderCostMinimum

/-! The true clipped deficit is continuous in the order for every fixed entropy, with no need to remove the support thresholds. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

open MeasureTheory
variable {x y a b : ℝ} {i j : ℕ} {f : ℝ → ℝ}

variable [NeZero n]

theorem ordercost18_result (ha : 1 < α) (i : ℕ) (h : ℝ) :
    ContinuousAt (fun t => twindeficit18D n i t h) α := by
  by_cases hs : List12Slot n h i
  · have h₁ : 0 < i := hs.1
    have hh : h ∈ Icc 0 (log n) := by
      have he := Real.log_le_log (Nat.cast_pos.mpr h₁) (Nat.cast_le.mpr hs.2.1)
      rcases hs.2.2 with rfl|h'
      · exact ⟨Real.log_nonneg (by exact_mod_cast h₁),he⟩
      exact ⟨h'.1.le,h'.2.le.trans he⟩
    simp only [twindeficit18D,if_pos hs]
    exact continuousAt_const.min ((ordercost18_slot ha hs).sub (ordercost18_minimum ha hh))
  simp only [twindeficit18D,if_neg hs]
  exact continuousAt_const

end Selection
