import Run18PhaseRankTail

/-! One ceiling recovers the exact number of remaining roots, even at an endpoint root. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

variable {upper : Bool}

variable {x y : ℝ} {N j : ℕ}

theorem anglecount18_ceil (hx : (N:ℝ) < x) (hy : x ≤ (N:ℝ)+1) :
    ⌈x⌉₊ = N+1 := by
  apply le_antisymm
  · apply Nat.ceil_le.mpr
    simpa using hy
  exact Nat.succ_le_of_lt (Nat.lt_ceil.mpr hx)

theorem anglecount18_phase (F : ℝ → ℝ) (t : ℝ)
    (he : x = (N:ℝ) + phasearc18Start F t + 1/2) :
    ⌈x⌉₊ = N+1 := by
  obtain ⟨ha,hb⟩ := phaserank18_bounds F t
  apply anglecount18_ceil <;> linarith

end Selection
