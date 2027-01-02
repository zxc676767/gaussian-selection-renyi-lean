import Run18ShiftPairDerivative

/-! Strict finite comparisons, including a zero endpoint. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection


variable {x y s t u a b m : ℝ}

theorem shiftpair18_rise (hs : s < t)
    (hh : ∀ u ∈ Ioo s t, 0 < x+u ∧ x+u < y-u ∧ (x+u)*(y-u) < 1) :
    shiftpair18G x y s < shiftpair18G x y t := by
  refine strictMonoOn_of_deriv_pos (convex_Icc s t) (shiftpair18_cont x y).continuousOn
    ?_ (left_mem_Icc.mpr hs.le) (right_mem_Icc.mpr hs.le) hs
  intro u hu
  rw [interior_Icc] at hu
  obtain ⟨hp,hq,h⟩ := hh u hu
  exact shiftpair18_up hp hq h

theorem shiftpair18_fall (hs : s < t)
    (hh : ∀ u ∈ Ioo s t, 0 < x+u ∧ x+u < y-u ∧ 1 < (x+u)*(y-u)) :
    shiftpair18G x y t < shiftpair18G x y s := by
  refine strictAntiOn_of_deriv_neg (convex_Icc s t) (shiftpair18_cont x y).continuousOn
    ?_ (left_mem_Icc.mpr hs.le) (right_mem_Icc.mpr hs.le) hs
  intro u hu
  rw [interior_Icc] at hu
  obtain ⟨hp,hq,h⟩ := hh u hu
  exact shiftpair18_down hp hq h

end Selection
