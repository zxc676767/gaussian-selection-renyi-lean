import Run18FillCompact

/-! Existence of optimizers and feasibility at every cardinality. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection


variable {d r : ℕ} {p q : Fin d → ℝ} {m : ℝ} {s : Finset (Fin d)}

theorem fill18_labels (hr : r ≤ d) : ∃ s : Finset (Fin d), s.card = r := by
  obtain ⟨s,_,hs⟩ := Finset.exists_subset_card_eq
    (show r ≤ (Finset.univ : Finset (Fin d)).card by simpa using hr)
  exact ⟨s,hs⟩

theorem fill18_min [NeZero d] (hm : 0 < m) :
    ∃ p ∈ shiftpair18Set d m, IsMinOn shiftpair18Cost (shiftpair18Set d m) p :=
  (fill18_compact d m).exists_isMinOn ⟨_,fill18_const hm⟩ (fill18_continuous d).continuousOn

theorem fill18_max [NeZero d] (hm : 0 < m) :
    ∃ p ∈ shiftpair18Set d m, IsMaxOn shiftpair18Cost (shiftpair18Set d m) p :=
  (fill18_compact d m).exists_isMaxOn ⟨_,fill18_const hm⟩ (fill18_continuous d).continuousOn

end Selection
