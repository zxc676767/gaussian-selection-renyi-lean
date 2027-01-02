import Run18ShiftPairBand

/-! A nonconstant positive pair admits strict descent. The competing
pair either merges on one atom or equalizes the two. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection


variable {x y s t u a b m : ℝ}

theorem shiftpair18_merge (hx : 0 < x) (hy : x < y) (hh : x*y ≤ 1) :
    shiftpair18G x y (-x) < shiftpair18G x y 0 := by
  apply shiftpair18_rise (neg_lt_zero.mpr hx)
  rintro u ⟨hp,hq⟩
  refine ⟨by linarith,by linarith,?_⟩
  linarith only [hh,mul_neg_of_neg_of_pos hq (sub_pos.mpr hy),sq_nonneg u]

theorem shiftpair18_equal (hx : 0 < x) (hy : x < y) (hh : 1 ≤ x*y) :
    shiftpair18G x y ((y-x)/2) < shiftpair18G x y 0 := by
  apply shiftpair18_fall (by linarith)
  rintro u ⟨hp,hq⟩
  refine ⟨by linarith,by linarith,?_⟩
  linarith only [hh,mul_pos hp (show 0 < y-x-u by linarith only [hp,hq])]

theorem shiftpair18_min (hx : 0 < x) (hy : x < y) :
    ∃ t, 0 ≤ x+t ∧ 0 ≤ y-t ∧ shiftpair18G x y t < shiftpair18G x y 0 := by
  rcases le_total (x*y) 1 with h|h
  · exact ⟨-x,by linarith,by linarith,shiftpair18_merge hx hy h⟩
  exact ⟨(y-x)/2,by linarith,by linarith,shiftpair18_equal hx hy h⟩

end Selection
