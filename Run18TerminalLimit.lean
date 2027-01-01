import Run18TerminalLocal

/-! Removing the positive lower cutoff. This limit holds even if
the optimal uniform threshold vanishes. If it is positive, all
sufficiently small truncations give the exact answer. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection


variable {C b : ℝ}

theorem terminal18_limit (hC : 0 ≤ C) :
    Tendsto (terminal18Approx C) (𝓝[>] 0) (𝓝 (terminal18Star C)) := by
  apply tendsto_order.mpr
  constructor
  · intro t ht
    filter_upwards [self_mem_nhdsWithin] with b hb
    exact ht.trans_le (terminal18_lower hC hb)
  intro w hw
  have he : ∃ a ∈ terminal18Fails C, a < w := by
    by_contra! h
    exact hw.not_le (le_csInf ⟨C,Or.inl rfl⟩ h)
  obtain ⟨a,ha,hlt⟩ := he
  rcases ha with h|h
  · subst a
    filter_upwards [self_mem_nhdsWithin] with b hb
    exact (csInf_le ((terminal18_bdd hC).mono (terminal18_subset hb))
      (terminal18_mem _ _)).trans_lt hlt
  have hv : ∀ᶠ b in 𝓝[>] (0:ℝ), b < a :=
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds h.1)
  filter_upwards [self_mem_nhdsWithin,hv] with b hb hba
  have hx : a ∈ terminal18Local C b :=
    (terminal18_local hb).mpr (Or.inr ⟨hba.le,Or.inr h⟩)
  exact (csInf_le ((terminal18_bdd hC).mono (terminal18_subset hb)) hx).trans_lt hlt

theorem terminal18_stops (hC : 0 ≤ C) (ht : 0 < terminal18Star C) :
    ∀ᶠ b in 𝓝[>] (0:ℝ), terminal18Approx C b = terminal18Star C := by
  have hv : ∀ᶠ b in 𝓝[>] (0:ℝ), b < terminal18Star C :=
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds ht)
  filter_upwards [self_mem_nhdsWithin,hv] with b hb hbt
  exact terminal18_exact hC hb hbt.le

end Selection
