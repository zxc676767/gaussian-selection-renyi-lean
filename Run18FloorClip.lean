import Run18FloorTarget

noncomputable section
open Real
namespace Selection

variable {n : ℕ} [NeZero n] {p : Fin n → ℝ} {b h : ℝ}

theorem Floor18Case.clip (s : Floor18Case b h p) :
    min (floor18S p b) floor18Z ≤ floor18V n b h ∧
      floor18V n b h ≤ max (floor18S p b + 2*b*log 2) floor18Z := by
  obtain ⟨_,hl,hu⟩ := s.location
  refine ⟨le_min ((min_le_left _ _).trans hu)
      ((min_le_right _ _).trans (le_max_right _ _)),?_⟩
  exact (min_le_right _ _).trans (max_le_max (sub_le_iff_le_add.mp hl) le_rfl)

end Selection
