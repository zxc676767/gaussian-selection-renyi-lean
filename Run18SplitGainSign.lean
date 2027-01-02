import Run18SplitGainRoot

/-! Exact comparisons in terms of total mass, including equality. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection


variable {c t u x y m : ℝ}

theorem splitgain18_sign (hc : 1 ≤ c) (ht : √c ≤ t) :
    (splitgain18D c t < 0 ↔ splitgain18M c t < splitgain18Threshold c) ∧
    (splitgain18D c t = 0 ↔ splitgain18M c t = splitgain18Threshold c) ∧
    (0 < splitgain18D c t ↔ splitgain18Threshold c < splitgain18M c t) := by
  obtain ⟨hu,he⟩ := splitgain18_root hc
  have hp := mem_Ici.mpr ht
  have hq := mem_Ici.mpr hu
  have hd := splitgain18_rise hc
  have hm := splitgain18_mass_strict hc
  rw [← he,splitgain18Threshold,hd.lt_iff_lt hp hq,hd.eq_iff_eq hp hq,
    hd.lt_iff_lt hq hp,hm.lt_iff_lt hp hq,hm.eq_iff_eq hp hq,hm.lt_iff_lt hq hp]
  simp

theorem splitgain18_two : splitgain18Threshold 1 = 2 := by
  have hh : splitgain18T 1 = 1 := (splitgain18_exists le_rfl).unique
    (splitgain18_root le_rfl) ⟨sqrt_one.le,splitgain18_one le_rfl⟩
  rw [splitgain18Threshold,hh,splitgain18_top le_rfl]
  norm_num

theorem splitgain18_location (hc : 1 < c) :
    splitgain18Threshold c ∈ Ioo (2*√c) (c+1) := by
  have hl := (splitgain18_sign hc.le (le_refl √c)).1.mp (splitgain18_lower hc)
  have hp := zero_lt_one.trans hc
  have hh : √c ≤ c := sqrt_le_iff.mpr ⟨hp.le,by nlinarith only [hc]⟩
  have hu := (splitgain18_sign hc.le hh).2.2.mp (splitgain18_higher hc)
  rw [splitgain18_bottom hc.le] at hl
  rw [splitgain18_top hc.le] at hu
  exact ⟨hl,hu⟩

end Selection
