import Run18MassBridgeChoice

/-! The full set of sorted minima and the full set of winning support cardinalities come from the same finite list of integral expressions. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

open MeasureTheory
variable {r j : ℕ} {p q : Fin n → ℝ} {right : Bool}

variable [NeZero n]

theorem massbridge18_result (ha : 1 < α) (hh : h ∈ Ioo 0 (log n)) :
    Orbit11Opt false α h p ∧ Antitone p ↔
      ∃ right m, MassBridge18Win n α h right m ∧ p = masslist18P n right m α h := by
  constructor
  · rintro ⟨hp,hs⟩
    obtain ⟨t,i,hw,σ,he⟩ := massbridge18_cover ha hh.1 hp
    exact ⟨t,i,hw,massbridge18_equal hs (massbridge18_feasible ha hw.1).2.2.2.1 σ he⟩
  rintro ⟨t,i,hw,rfl⟩
  exact ⟨massbridge18_opt ha hh hw,(massbridge18_feasible ha hw.1).2.2.2.1⟩

theorem massbridge18_sizes (ha : 1 < α) (hh : h ∈ Ioo 0 (log n)) :
    j ∈ Orbit11Supports false n α h ↔
      ∃ right m, MassBridge18Win n α h right m ∧ j = m+1 := by
  rw [orbit11_supports_iff ha]
  constructor
  · rintro ⟨p,hp,rfl⟩
    obtain ⟨t,i,hw,σ,he⟩ := massbridge18_cover ha hh.1 hp
    refine ⟨t,i,hw,?_⟩
    rw [he,orbit11_support_perm]
    exact (massbridge18_feasible ha hw.1).2.2.2.2
  rintro ⟨t,i,hw,rfl⟩
  exact ⟨_,massbridge18_opt ha hh hw,(massbridge18_feasible ha hw.1).2.2.2.2⟩

end Selection
