import Run18TerminalThreshold

/-! Local failure sets are exactly closed truncations in the order
variable, apart from the sentinel. No compactness of the bad set
is assumed. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection


variable {C a b t : ℝ}

theorem terminal18_local (hb : 0 < b) :
    a ∈ terminal18Local C b ↔ a = C ∨ b ≤ a ∧ a ∈ terminal18Fails C := by
  constructor
  · rintro (h|⟨h,n,hn,he⟩)
    · exact Or.inl h
    exact Or.inr ⟨h,Or.inr ⟨hb.trans_le h,n,(Finset.mem_Icc.mp hn).1,he⟩⟩
  rintro (h|⟨ha,h⟩)
  · exact Or.inl h
  rcases h with h|⟨_,n,hn,he⟩
  · exact Or.inl h
  right
  constructor
  · exact ha
  by_contra! hx
  exact he ((terminal18_finite hb ha).mpr hx n hn)

theorem terminal18_mem (C b : ℝ) : C ∈ terminal18Local C b := Or.inl rfl

theorem terminal18_subset (hb : 0 < b) :
    terminal18Local C b ⊆ terminal18Fails C :=
  fun _ h => ((terminal18_local hb).mp h).elim Or.inl (fun hx => hx.2)

theorem terminal18_lower (hC : 0 ≤ C) (hb : 0 < b) :
    terminal18Star C ≤ terminal18Approx C b :=
  le_csInf ⟨C,terminal18_mem _ _⟩
    (fun _ ha => csInf_le (terminal18_bdd hC) (terminal18_subset hb ha))

theorem terminal18_mono (hC : 0 ≤ C) (hb : 0 < b) (ht : b ≤ t) :
    terminal18Approx C b ≤ terminal18Approx C t := by
  have ht' := hb.trans_le ht
  refine le_csInf ⟨C,terminal18_mem _ _⟩ (fun a ha =>
    csInf_le ((terminal18_bdd hC).mono (terminal18_subset hb)) ?_)
  rw [terminal18_local hb]
  exact ((terminal18_local ht').mp ha).imp_right fun h => ⟨ht.trans h.1,h.2⟩

theorem terminal18_exact (hC : 0 ≤ C) (hb : 0 < b) (ht : b ≤ terminal18Star C) :
    terminal18Approx C b = terminal18Star C := by
  refine le_antisymm ?_ (terminal18_lower hC hb)
  refine le_csInf ⟨C,Or.inl rfl⟩ (fun a ha =>
    csInf_le ((terminal18_bdd hC).mono (terminal18_subset hb)) ?_)
  exact (terminal18_local hb).mpr (Or.inr ⟨ht.trans (csInf_le (terminal18_bdd hC) ha),ha⟩)

end Selection
