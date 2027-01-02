import Run18ShiftPairBand

/-! Both directions of a profitable transfer for the upper problem. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection


variable {x y s t u a b m : ℝ}

theorem shiftpair18_inward (hx : 0 ≤ x) (hy : x < y) (hh : x*y < 1) :
    ∃ t, 0 ≤ x+t ∧ 0 ≤ y-t ∧ shiftpair18G x y 0 < shiftpair18G x y t := by
  have hp := hx.trans_lt hy
  obtain ⟨a,ha,hb⟩ := exists_between (lt_min (show x < (x+y)/2 by linarith)
    ((lt_div_iff₀ hp).mpr hh))
  obtain ⟨h1,h2⟩ := lt_min_iff.mp hb
  refine ⟨a-x,by linarith,by linarith,?_⟩
  apply shiftpair18_rise (sub_pos.mpr ha)
  rintro u ⟨hu,hv⟩
  refine ⟨by linarith,by linarith,?_⟩
  have h3 := (lt_div_iff₀ hp).mp h2
  have h4 := mul_lt_mul_of_pos_right (show x+u < a by linarith) hp
  exact (mul_le_mul_of_nonneg_left (sub_le_self y hu.le)
    (add_nonneg hx hu.le)).trans_lt (h4.trans h3)

theorem shiftpair18_outward (hx : 0 ≤ x) (hy : x ≤ y) (hh : 1 < x*y) :
    ∃ t, 0 ≤ x+t ∧ 0 ≤ y-t ∧ shiftpair18G x y 0 < shiftpair18G x y t := by
  have hp := pos_of_mul_pos_right (zero_lt_one.trans hh) hx
  obtain ⟨a,ha,hb⟩ := exists_between ((div_lt_iff₀ hp).mpr hh)
  have h0 := (one_div_pos.mpr hp).trans ha
  refine ⟨a-x,by linarith,by linarith,?_⟩
  apply shiftpair18_fall (sub_neg.mpr hb)
  rintro u ⟨hu,hv⟩
  refine ⟨by linarith,by linarith,?_⟩
  have h3 := (div_lt_iff₀ hp).mp ha
  have h4 := mul_lt_mul_of_pos_right (show a < x+u by linarith) hp
  exact (h3.trans h4).trans_le (mul_le_mul_of_nonneg_left
    (show y ≤ y-u by linarith only [hv]) (by linarith))

end Selection
