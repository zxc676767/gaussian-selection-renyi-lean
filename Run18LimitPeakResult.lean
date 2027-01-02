import Run18LimitPeakSufficient

/-! Exact membership on both sides of the transition and at equality. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection


variable {c : ℕ} {p : Fin (c+1) → ℝ} {i j : Fin (c+1)} {m t : ℝ}


theorem limitpeak18_iff (hc : 1 ≤ c) (hm : 0 < m) :
    p ∈ limitpeak18Maxima c m ↔
      (m ≤ splitgain18Threshold c ∧ p = limitpeak18Equal c m) ∨
      (splitgain18Threshold c ≤ m ∧
        ∃ i, p = limitpeak18Split (splitgain18Big c m) i) := by
  constructor
  · intro h
    rcases limitpeak18_necessary hc hm h with rfl|hh
    · exact Or.inl ⟨limitpeak18_not_equal hc h,rfl⟩
    exact Or.inr hh
  rintro (⟨hl,rfl⟩|⟨hh,i,rfl⟩)
  · exact limitpeak18_small hc hm hl
  exact limitpeak18_large hc hm hh i

theorem limitpeak18_below (hc : 1 ≤ c) (hm : 0 < m) (hl : m < splitgain18Threshold c) :
    limitpeak18Maxima c m = {limitpeak18Equal c m} := by
  ext p
  simp only [limitpeak18_iff hc hm,hl.le,hl.not_le,true_and,false_and,or_false,mem_singleton_iff]

theorem limitpeak18_above (hc : 1 ≤ c) (hm : 0 < m) (hh : splitgain18Threshold c < m) :
    limitpeak18Maxima c m = range (limitpeak18Split (c := c) (splitgain18Big c m)) := by
  ext p
  simp only [limitpeak18_iff hc hm,hh.le,hh.not_le,true_and,false_and,false_or,mem_range]
  exact exists_congr fun _ => eq_comm

theorem limitpeak18_tie (hc : 1 ≤ c) (hm : 0 < m) (he : m = splitgain18Threshold c) :
    limitpeak18Maxima c m = {limitpeak18Equal c m} ∪
      range (limitpeak18Split (c := c) (splitgain18Big c m)) := by
  ext p
  simp only [limitpeak18_iff hc hm,he.le,he.ge,true_and,mem_union,mem_singleton_iff,mem_range]
  exact or_congr Iff.rfl (exists_congr fun _ => eq_comm)

end Selection
