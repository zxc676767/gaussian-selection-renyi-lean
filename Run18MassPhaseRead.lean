import Run18MassBridgeResult
import Run18TwinJumpResult

/-! Both adjacent support sets and the signed jump can be read from the mass integrals alone. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

open MeasureTheory
variable {r j : ℕ} {p q : Fin n → ℝ} {right : Bool}
variable [NeZero n]

def massphase18Bad (n i : ℕ) (α : ℝ) :=
  {h ∈ Ioo 0 (log n) | ¬∃ t m, MassBridge18Win n α h t m ∧ i = m+1}

def massphase18L (right : Bool) (n i : ℕ) (α h : ℝ) :=
  twinmeasure18Span (twinsides18R n h)
    (twinsides18At right h ⁻¹' massphase18Bad n i α)

theorem massphase18_bad (ha : 1 < α) (j : ℕ) :
    massphase18Bad n j α = twinmeasure18Bad n j α := by
  ext h
  simp only [massphase18Bad,twinmeasure18Bad,mem_setOf_eq]
  by_cases hh : h ∈ Ioo 0 (log n)
  · rw [massbridge18_sizes ha hh]
  simp [hh]

theorem massphase18_read (ha : 1 < α) (right : Bool) (j : ℕ) (h : ℝ) :
    massphase18L right n j α h = twinread18L right n j α h := by
  rw [massphase18L,massphase18_bad (n:=n) ha,twinread18L]

theorem massphase18_side (ha : 1 < α) (hh : h ∈ Ioo 0 (log n)) (right : Bool) :
    twinsides18Set right n α h = {twinjump18J right n α h} ∧
      ∀ j, 0 < massphase18L right n j α h ↔ j ∈ twinsides18Set right n α h := by
  refine ⟨(twinjump18_index ha hh right).2.2,fun j => ?_⟩
  rw [massphase18_read (n:=n) ha,twinread18_result ha hh]

def massphase18D (n : ℕ) (α h : ℝ) :=
  ∑ j ∈ Finset.Icc 2 n, ((if 0 < massphase18L false n j α h then (j:ℤ) else 0) -
    (if 0 < massphase18L true n j α h then (j:ℤ) else 0))

theorem massphase18_signed (ha : 1 < α) (h : ℝ) :
    massphase18D n α h = twinjump18D n α h := by
  simp only [massphase18D,massphase18_read (n:=n) ha,Finset.sum_sub_distrib,
    twinjump18D,twinread18Index]

end Selection
