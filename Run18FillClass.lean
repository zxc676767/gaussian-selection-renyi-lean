import Run18FillNecessary

/-! Sufficiency by comparison with an actual minimizer. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection


variable {d r : ℕ} {p q : Fin d → ℝ} {m : ℝ} {s : Finset (Fin d)}

theorem fill18_sufficient [NeZero d] (hm : 0 < m)
    (hs : Rung18Win d m s.card) :
    fill18Pad m s ∈ shiftpair18Set d m ∧
    IsMinOn shiftpair18Cost (shiftpair18Set d m) (fill18Pad m s) := by
  obtain ⟨q,hq,ho⟩ := fill18_min (d := d) hm
  have hr := fill18_necessary hm hq ho
  have hh := hs.2 _ hr.1
  have he : shiftpair18Cost (fill18Pad m s) ≤ shiftpair18Cost q := by
    rw [fill18_value m hs.1.1,fill18_cost hm hq ho]
    exact mul_le_mul_of_nonneg_left (add_le_add hh (le_refl 1)) hm.le
  refine ⟨fill18_feasible hm hs.1.1,isMinOn_iff.mpr ?_⟩
  exact fun q' hq' => he.trans (isMinOn_iff.mp ho q' hq')

theorem fill18_iff [NeZero d] (hm : 0 < m) (p : Fin d → ℝ) :
    p ∈ shiftpair18Set d m ∧ IsMinOn shiftpair18Cost (shiftpair18Set d m) p ↔
      ∃ s : Finset (Fin d), Rung18Win d m s.card ∧ p = fill18Pad m s := by
  constructor
  · rintro ⟨hp,ho⟩
    exact ⟨_,fill18_necessary hm hp ho,fill18_uniform hm hp ho⟩
  rintro ⟨s,hs,rfl⟩
  exact fill18_sufficient hm hs

end Selection
