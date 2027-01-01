import Run18ScanDefect

/-! The set of orders that fail at a fixed dimension is detected
by a single positive length. -/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology
namespace Selection


variable {n : ℕ} [NeZero n] {a : ℝ}

theorem scan18_fail (hn : 1 < n) (ha : 1 < a) :
    (scan18Fail n a).Nonempty ↔ ¬ Ray18All n a := by
  constructor
  · rintro ⟨z,hz,hg⟩ h
    obtain ⟨hp,ht⟩ := scan18_mass hn hz
    have hh := (ray18_valid hn ha).mpr h _ hp ht
    exact hg.ne' ((scan18_gap hn ha hz).mpr ((orbit12_dual ha).mp hh).2)
  intro h
  by_contra he
  apply h
  intro y hy
  obtain ⟨z,hz,hm⟩ := scan18_index ha hy
  have hg : scan18Gap n a z ≤ 0 := le_of_not_gt fun hv => he ⟨z,hz,hv⟩
  have hw := (scan18_gap hn ha hz).mp (le_antisymm hg (scan18_nonneg hn ha hz))
  rw [hm] at hw
  exact ⟨_,hw,(scan18_mass hn hz).2⟩

theorem scan18_test (hn : 1 < n) (ha : 1 < a) :
    0 < orbit12Length (scan18Fail n a) ↔ ¬ Ray18All n a := by
  have ho := scan18_open hn ha
  rw [orbit12_length_pos ho.measurableSet (show scan18Fail n a ⊆ Ioo (1/(n:ℝ)) 1
    from fun _ h => h.1),ho.measure_pos_iff volume,scan18_fail hn ha]

end Selection
