import Run18MassBlockResult
import Run18TwinJumpResult

/-! The nested integral using the compressed list recovers both adjacent supports, including when the initial dimension is itself feasible only at one boundary. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

open MeasureTheory
variable {r j i : ℕ} {c v : ℝ} {right : Bool}
variable [NeZero n] [NeZero k]

def massfloor18Bad (n k j : ℕ) (α : ℝ) :=
  {h ∈ Ioo 0 (log n) | ¬MassBlock18Win n k α h j}

def massfloor18L (right : Bool) (n k j : ℕ) (α h : ℝ) :=
  twinmeasure18Span (twinsides18R n h)
    (twinsides18At right h ⁻¹' massfloor18Bad n k j α)

theorem massfloor18_bad (ha : 1 < α) (hk : k ≤ n) (j : ℕ) :
    massfloor18Bad n k j α = twinmeasure18Bad n j α := by
  ext t
  simp only [massfloor18Bad,twinmeasure18Bad,mem_setOf_eq]
  by_cases hh : t ∈ Ioo 0 (log n)
  · rw [massblock18_result ha (Ioo_subset_Ioc_self hh) hk]
  simp [hh]

theorem massfloor18_read (ha : 1 < α) (hk : k ≤ n) (hh : h ∈ Ioo 0 (log n))
    (t : Bool) (j : ℕ) :
    0 < massfloor18L t n k j α h ↔ j ∈ twinsides18Set t n α h := by
  rw [massfloor18L,massfloor18_bad ha hk]
  exact twinread18_result ha hh t j

end Selection
