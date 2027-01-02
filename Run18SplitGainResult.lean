import Run18SplitGainSign
import Run18SplitGainBig

/-! Complete comparison between the two limiting upper profiles.
The critical mass itself is attainable. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection


variable {c t u x y m : ℝ}

theorem splitgain18_admissible (hc : 1 ≤ c) : 2*√c ≤ splitgain18Threshold c :=
  (splitgain18_identify hc (splitgain18_root hc).1 rfl).1

theorem splitgain18_compare (hc : 1 ≤ c) (hm : 2*√c ≤ m) :
    (splitgain18D c (splitgain18Big c m) < 0 ↔ m < splitgain18Threshold c) ∧
    (splitgain18D c (splitgain18Big c m) = 0 ↔ m = splitgain18Threshold c) ∧
    (0 < splitgain18D c (splitgain18Big c m) ↔ splitgain18Threshold c < m) := by
  obtain ⟨ht,he⟩ := splitgain18_big hc hm
  simpa only [he] using splitgain18_sign hc ht

theorem splitgain18_unique (hc : 1 ≤ c) :
    ∃! m : ℝ, 2*√c ≤ m ∧ splitgain18D c (splitgain18Big c m) = 0 := by
  have hh := splitgain18_admissible hc
  exact ⟨splitgain18Threshold c,⟨hh,(splitgain18_compare hc hh).2.1.mpr rfl⟩,
    fun m hm => (splitgain18_compare hc hm.1).2.1.mp hm.2⟩

end Selection
