import Run18SameTieResult
import Run18MassBridgeOrder

/-! Sorted minimizers are nonunique at only finitely many positive entropies. This includes ties at one support size. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

open MeasureTheory
variable {r j : ℕ} {p q : Fin n → ℝ} {right : Bool}
variable [NeZero n]

def massphase18T (n : ℕ) [NeZero n] (α : ℝ) :=
  {h : ℝ | 0 < h ∧ {p : Fin n → ℝ | Orbit11Opt false α h p ∧ Antitone p}.Nontrivial}

theorem massphase18_ties (ha : 1 < α) : (massphase18T n α).Finite := by
  refine (sametie18_result (n:=n) ha).subset ?_
  rintro h ⟨hh,p,⟨hp,hs⟩,q,⟨hq,ht⟩,hne⟩
  refine ⟨hh,p,q,hp,hq,?_⟩
  rintro ⟨σ,he⟩
  exact hne (massbridge18_equal hs ht σ he)

end Selection
