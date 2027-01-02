import Run18LimitPeakResult

/-! Separate the labelled maximizers whenever the split is nonconstant. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection


variable {c : ℕ} {p : Fin (c+1) → ℝ} {i j : Fin (c+1)} {m t : ℝ}


theorem limitpeak18_gap (ht : 1 < t) : t ≠ 1/t := by
  have hp := zero_lt_one.trans ht
  exact (lt_trans ((div_lt_one hp).mpr ht) ht).ne'

theorem limitpeak18_injective (ht : 1 < t) :
    Function.Injective (limitpeak18Split (c := c) t) := by
  intro i j he
  by_contra h
  have hi := congrFun he i
  rw [limitpeak18Split,if_pos rfl,limitpeak18Split,if_neg h] at hi
  exact limitpeak18_gap ht hi

theorem limitpeak18_disjoint (hc : 1 ≤ c) (ht : 1 < t) (m : ℝ) :
    Disjoint ({limitpeak18Equal c m} : Set (Fin (c+1) → ℝ)) (range (limitpeak18Split t)) := by
  letI : Nontrivial (Fin (c+1)) :=
    Fintype.one_lt_card_iff_nontrivial.mp (by rw [Fintype.card_fin]; omega)
  apply Set.disjoint_left.mpr
  rintro p hp ⟨i,rfl⟩
  obtain ⟨j,hj⟩ := exists_ne i
  have he := mem_singleton_iff.mp hp
  have hi := (congrFun he i).trans (congrFun he j).symm
  rw [limitpeak18Split,if_pos rfl,limitpeak18Split,if_neg hj] at hi
  exact limitpeak18_gap ht hi

theorem limitpeak18_range (c : ℕ) (ht : 1 < t) :
    (range (limitpeak18Split (c := c) t)).ncard = c+1 := by
  rw [← image_univ,ncard_image_of_injective _ (limitpeak18_injective ht),
    ncard_univ,Nat.card_eq_fintype_card,Fintype.card_fin]

end Selection
