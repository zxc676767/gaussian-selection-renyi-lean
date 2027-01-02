import Run18FillResult

/-! Count labelled limiting minimizers by recovering the chosen labels. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection


variable {d r : ℕ} {p q : Fin d → ℝ} {m : ℝ} {s : Finset (Fin d)}

theorem fill18_support (hm : 0 < m) (s : Finset (Fin d)) :
    positiveSupport (fill18Pad m s) = s := by
  ext i
  rw [mem_positiveSupport,fill18Pad]
  by_cases hi : i ∈ s
  · have hp := Finset.card_pos.mpr (show s.Nonempty from ⟨i,hi⟩)
    rw [if_pos hi]
    exact iff_of_true (div_pos hm (Nat.cast_pos.mpr hp)) hi
  rw [if_neg hi]
  exact iff_of_false (lt_irrefl _) hi

theorem fill18_injective (hm : 0 < m) :
    Function.Injective (fill18Pad m : Finset (Fin d) → Fin d → ℝ) :=
  (show Function.LeftInverse positiveSupport (fill18Pad m : Finset (Fin d) → Fin d → ℝ)
    from fill18_support hm).injective

theorem fill18_count (hm : 0 < m) (r : ℕ) :
    (fill18Family d m r).ncard = d.choose r := by
  have he : {s : Finset (Fin d) | s.card = r} =
      (↑((Finset.univ : Finset (Fin d)).powersetCard r) : Set (Finset (Fin d))) := by
    ext s
    simp
  rw [fill18Family,ncard_image_of_injective _ (fill18_injective hm),he,
    ncard_coe_Finset,Finset.card_powersetCard,Finset.card_univ,Fintype.card_fin]

theorem fill18_disjoint (hm : 0 < m) (r : ℕ) :
    Disjoint (fill18Family d m r) (fill18Family d m (r+1)) := by
  apply Set.disjoint_left.mpr
  rintro _ ⟨s,hs,rfl⟩ ⟨t,ht,he⟩
  have h := fill18_injective hm he
  change s.card = r at hs
  change t.card = r+1 at ht
  subst t
  omega

end Selection
