import Run18LimitPeakNecessary
import Run18LimitPeakCompare

/-! Both directions use existence on the closed simplex.
This also handles the threshold where the two costs coincide. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection


variable {c : ℕ} {p : Fin (c+1) → ℝ} {i j : Fin (c+1)} {m t : ℝ}

theorem limitpeak18_small (hc : 1 ≤ c) (hm : 0 < m) (hl : m ≤ splitgain18Threshold c) :
    limitpeak18Equal c m ∈ limitpeak18Maxima c m := by
  obtain ⟨q,hq,ho⟩ := fill18_max (d := c+1) hm
  have he : shiftpair18Cost q ≤ shiftpair18Cost (limitpeak18Equal c m) := by
    rcases limitpeak18_necessary hc hm (show q ∈ limitpeak18Maxima c m from ⟨hq,ho⟩) with
      h|⟨hh,i,h⟩
    · exact le_of_eq (congrArg shiftpair18Cost h)
    rw [h]
    exact ((limitpeak18_available hc hh i).2.2.mpr (le_antisymm hl hh)).ge
  exact ⟨limitpeak18_equal c hm,isMaxOn_iff.mpr (fun p hp =>
    (isMaxOn_iff.mp ho p hp).trans he)⟩

theorem limitpeak18_large (hc : 1 ≤ c) (hm : 0 < m) (hh : splitgain18Threshold c ≤ m)
    (i : Fin (c+1)) :
    limitpeak18Split (splitgain18Big c m) i ∈ limitpeak18Maxima c m := by
  obtain ⟨q,hq,ho⟩ := fill18_max (d := c+1) hm
  obtain ⟨hf,hl,_⟩ := limitpeak18_available hc hh i
  have he : shiftpair18Cost q ≤ shiftpair18Cost (limitpeak18Split (splitgain18Big c m) i) := by
    rcases limitpeak18_necessary hc hm (show q ∈ limitpeak18Maxima c m from ⟨hq,ho⟩) with
      h|⟨_,j,h⟩
    · rwa [h]
    rw [h]
    exact (limitpeak18_tied _ j i).le
  exact ⟨hf,isMaxOn_iff.mpr (fun p hp => (isMaxOn_iff.mp ho p hp).trans he)⟩

end Selection
