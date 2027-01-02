import Run18FillSupport
import Run18FillExists

/-! Necessity of the integer rule for a minimizer on the full simplex. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection


variable {d r : ℕ} {p q : Fin d → ℝ} {m : ℝ} {s : Finset (Fin d)}

theorem fill18_cost (hm : 0 < m) (hp : p ∈ shiftpair18Set d m)
    (ho : IsMinOn shiftpair18Cost (shiftpair18Set d m) p) :
    shiftpair18Cost p = m*(rung18P m (positiveSupport p).card+1) :=
  (congrArg shiftpair18Cost (fill18_uniform hm hp ho)).trans
    (fill18_value m (fill18_mass hm hp))

theorem fill18_necessary (hm : 0 < m) (hp : p ∈ shiftpair18Set d m)
    (ho : IsMinOn shiftpair18Cost (shiftpair18Set d m) p) :
    Rung18Win d m (positiveSupport p).card := by
  have ht : (positiveSupport p).card ≤ d := by
    simpa using Finset.card_le_univ (positiveSupport p)
  refine ⟨⟨fill18_mass hm hp,ht⟩,?_⟩
  rintro j ⟨hj,hj'⟩
  obtain ⟨s,hs⟩ := fill18_labels hj'
  have hh : 0 < s.card := hs.symm ▸ (show 0 < j from hj)
  have hc := isMinOn_iff.mp ho _ (fill18_feasible hm hh)
  rw [fill18_cost hm hp ho,fill18_value m hh,hs] at hc
  exact le_of_add_le_add_right (le_of_mul_le_mul_left hc hm)

end Selection
