import Run18ValleyStrict

/-! Positive area is equivalent to a single weak inversion.
No analyticity or finiteness of the level sets is needed. -/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology
namespace Selection


variable {W t : ℝ} {f : ℝ → ℝ}

theorem valley18_positive (hf : ContinuousOn f (Icc 0 W)) :
    0 < valley18Area f W t ↔
      ∃ x y, 0 ≤ x ∧ x < y ∧ y ≤ W ∧ f y < t ∧ f y ≤ f x := by
  constructor
  · intro hp
    obtain ⟨⟨x,y⟩,hs⟩ := nonempty_of_measure_ne_zero (valley18_area.mp hp).ne'
    exact ⟨x,y,hs⟩
  rintro ⟨x,y,hx,hxy,hy,ht,hh⟩
  rcases hh.eq_or_lt with he|hl
  · by_cases hc : ∀ z ∈ Ioo x y, f z = f y
    · exact valley18_flat hx hxy hy ht hc
    push_neg at hc
    obtain ⟨z,hz,hz'⟩ := hc
    rcases hz'.lt_or_lt with hlt|hgt
    · exact valley18_strict hf hx hz.1 (hz.2.le.trans hy) (hlt.trans ht) (hlt.trans_eq he)
    exact valley18_strict hf (hx.trans hz.1.le) hz.2 hy ht hgt
  exact valley18_strict hf hx hxy hy ht hl

theorem valley18_zero (hf : ContinuousOn f (Icc 0 W)) :
    valley18Area f W t = 0 ↔
      ∀ x y, 0 ≤ x → x < y → y ≤ W → f y < t → f x < f y := by
  have hs : 0 ≤ valley18Area f W t := ENNReal.toReal_nonneg
  have he : valley18Area f W t = 0 ↔ ¬ 0 < valley18Area f W t :=
    ⟨fun h => not_lt.mpr h.le,fun h => le_antisymm (not_lt.mp h) hs⟩
  rw [he,valley18_positive hf]
  simp only [not_exists,not_and,not_le]

end Selection
