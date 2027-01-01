import Run18Residual

/-! Complete sign pattern if two contacts are known. -/
noncomputable section
open Set
namespace Selection

variable {x y r t s P Q M : ℝ}

theorem arc18_contacts (hx : 0 < x) (hy : 0 < y) (hr : 0 < r) (hs : s ≤ 1) (hrs : r < s)
    (hM : 0 ≤ M) (hu : arc18Residual x y P Q r = M)
    (hv : arc18Residual x y P Q s = M) (ht : t ∈ Ioc (0:ℝ) 1) :
    (M < arc18Residual x y P Q t ↔ t ∈ Ioo r s) ∧
    (arc18Residual x y P Q t = M ↔ t = r ∨ t = s) ∧
    (arc18Residual x y P Q t < M ↔ t < r ∨ s < t) := by
  have h1 (h : t < r) : arc18Residual x y P Q t < M := by
    by_contra! h'
    exact (arc18_superlevel hx hy ht.1 hs ⟨h,hrs⟩ hM h' hv.ge).ne hu.symm
  have h2 (h : s < t) : arc18Residual x y P Q t < M := by
    by_contra! h'
    exact (arc18_superlevel hx hy hr ht.2 ⟨hrs,h⟩ hM hu.ge h').ne hv.symm
  have hi : t ∈ Ioo r s → M < arc18Residual x y P Q t :=
    fun h => arc18_superlevel hx hy hr hs h hM hu.ge hv.ge
  have he : t = r ∨ t = s → arc18Residual x y P Q t = M := by
    rintro (rfl|rfl)
    · exact hu
    exact hv
  have ho : t < r ∨ s < t → arc18Residual x y P Q t < M := fun h => h.elim h1 h2
  have hall : t ∈ Ioo r s ∨ (t = r ∨ t = s) ∨ (t < r ∨ s < t) := by
    rcases lt_trichotomy t r with h|h|h
    · exact .inr (.inr (.inl h))
    · exact .inr (.inl (.inl h))
    rcases lt_trichotomy t s with g|g|g
    · exact .inl ⟨h,g⟩
    · exact .inr (.inl (.inr g))
    exact .inr (.inr (.inr g))
  refine ⟨⟨fun h => ?_,hi⟩,⟨fun h => ?_,he⟩,⟨fun h => ?_,ho⟩⟩
  · rcases hall with g|g|g
    · exact g
    · exact (h.ne (he g).symm).elim
    exact (h.not_le (ho g).le).elim
  · rcases hall with g|g|g
    · exact ((hi g).ne h.symm).elim
    · exact g
    exact ((ho g).ne h).elim
  rcases hall with g|g|g
  · exact ((hi g).not_le h.le).elim
  · exact (h.ne (he g)).elim
  exact g

end Selection
