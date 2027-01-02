import Run18LimitPeakCost

/-! When the split is available its cost dominates exactly on
and above the critical mass. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection


variable {c : ℕ} {p : Fin (c+1) → ℝ} {i j : Fin (c+1)} {m t : ℝ}

theorem limitpeak18_available (hc : 1 ≤ c) (hh : splitgain18Threshold c ≤ m)
    (i : Fin (c+1)) :
    limitpeak18Split (splitgain18Big c m) i ∈ shiftpair18Set (c+1) m ∧
    shiftpair18Cost (limitpeak18Equal c m) ≤
      shiftpair18Cost (limitpeak18Split (splitgain18Big c m) i) ∧
    (shiftpair18Cost (limitpeak18Equal c m) =
      shiftpair18Cost (limitpeak18Split (splitgain18Big c m) i) ↔ m = splitgain18Threshold c) := by
  have hc' : 1 ≤ (c:ℝ) := by exact_mod_cast hc
  have ha := (splitgain18_admissible hc').trans hh
  obtain ⟨ht,he⟩ := splitgain18_big hc' ha
  have hp := (zero_lt_one.trans_le (splitgain18_sqrt hc')).trans_le ht
  have hd := splitgain18_compare hc' ha
  refine ⟨limitpeak18_feasible hp he i,?_,?_⟩
  · rw [← sub_nonneg,limitpeak18_diff he i]
    exact le_of_not_gt fun h => hh.not_lt (hd.1.mp h)
  rw [eq_comm,← sub_eq_zero,limitpeak18_diff he i,hd.2.1]

theorem limitpeak18_not_equal (hc : 1 ≤ c)
    (ho : limitpeak18Equal c m ∈ limitpeak18Maxima c m) : m ≤ splitgain18Threshold c := by
  by_contra! h
  obtain ⟨hf,hl,he⟩ := limitpeak18_available hc h.le (0 : Fin (c+1))
  exact h.ne' (he.mp (le_antisymm hl (isMaxOn_iff.mp ho.2 _ hf)))

end Selection
