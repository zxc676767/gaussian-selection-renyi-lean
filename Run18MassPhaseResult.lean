import Run18MassPhaseTies
import Run18MassPhaseRead

/-! Corollary 181. A finite list of explicit integrals gives all sorted minima, retains ties and determines the adjacent supports and the signed jump. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

open MeasureTheory
variable {r j : ℕ} {p q : Fin n → ℝ} {right : Bool}
variable [NeZero n]

theorem corollary181 (ha : 1 < α) (hh : h ∈ Ioo 0 (log n)) :
    (∀ (t : Bool) m, MassList18Valid n h t m ↔
      ⌈exp h⌉₊ ≤ m+1 ∧ m+1 ≤ n ∧ (t = true ∨ ⌈exp h⌉₊ = m+1)) ∧
    (∀ (t : Bool) m, MassList18Valid n h t m →
      IntegrableOn (masscost18L (masscost18F m) (masslist18M t m α h)) (Ioi 0) ∧
        gaussianWidth (masslist18P n t m α h) = masslist18C t m α h) ∧
    (∀ p : Fin n → ℝ, Orbit11Opt false α h p ∧ Antitone p ↔
      ∃ t m, MassBridge18Win n α h t m ∧ p = masslist18P n t m α h) ∧
    (∀ j, j ∈ Orbit11Supports false n α h ↔
      ∃ t m, MassBridge18Win n α h t m ∧ j = m+1) ∧
    (massphase18T n α).Finite ∧
    (∀ t, twinsides18Set t n α h = {twinjump18J t n α h} ∧
      ∀ j, 0 < massphase18L t n j α h ↔ j ∈ twinsides18Set t n α h) ∧
    massphase18D n α h = (twinjump18J false n α h:ℤ) - (twinjump18J true n α h:ℤ) ∧
    (0 < massphase18D n α h ↔ twinjump18J true n α h < twinjump18J false n α h) ∧
    (massphase18D n α h < 0 ↔ twinjump18J false n α h < twinjump18J true n α h) := by
  refine ⟨fun t _ => masslist18_rows hh.1 t,
    fun _ _ hv => ⟨(masslist18_result ha hv).2,(massbridge18_feasible ha hv).2.2.1⟩,
    fun _ => massbridge18_result ha hh,fun _ => massbridge18_sizes ha hh,
    massphase18_ties ha, massphase18_side ha hh,?_⟩
  rw [massphase18_signed (n:=n) ha]
  exact ⟨twinjump18_formula ha hh,(twinjump18_result ha hh).1,(twinjump18_result ha hh).2.1⟩

end Selection
