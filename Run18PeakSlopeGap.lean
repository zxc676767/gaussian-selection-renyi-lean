import Run18PeakPinResult
import Run18TraceCrossAlgebra

/-! The predicted slope of a split profile exceeds the equal-tail slope. The dimension restriction excludes the double root at the merger. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {ι : Type*} {F : Filter ι} {b : ι → ℝ} {u h x t y m s : ℝ}

variable {n : ℕ} {p : Fin (n+1) → ℝ} {j : Fin (n+1)}

variable {r g f : ι → ℝ} {N : ι → ℕ}

variable {a ε : ℝ} {l : ℕ}

variable {c : ℕ}

theorem peakslope18_big (hc : 1 < c) (hm : splitgain18Threshold c ≤ m) :
    1 < splitgain18Big c m := by
  have h1 : 1 < (c:ℝ) := by exact_mod_cast hc
  exact limitpeak18_strict hc.le ((splitgain18_location h1).1.trans_le hm)

theorem peakslope18_gap (hc : 1 < c) (hm : splitgain18Threshold c ≤ m) :
    (log (m/↑(c+1 : ℕ)))^2 * tailtay18C <
      (log (splitgain18Big c m))^2 * tailtay18C := by
  have h1 : 1 ≤ (c:ℝ) := by exact_mod_cast hc.le
  have ht := (splitgain18_big h1 ((splitgain18_admissible h1).trans hm)).2
  have hs := splitgain18_factor h1 (peakslope18_big hc hm)
  rw [splitgain18A,ht] at hs
  rw [Nat.cast_succ]
  exact mul_lt_mul_of_pos_right (sub_pos.mp hs) tailunif18_pos

end Selection
