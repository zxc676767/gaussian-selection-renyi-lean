import Run18TwinReadSide
import Run18TwinMeasureResult

/-! Two nested indicator integrals recover each side of every prescribed interior entropy. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

open MeasureTheory
variable {x y a b : ℝ} {i j r : ℕ} {s : Set ℝ}
variable {right : Bool} [NeZero n]

def twinread18L (right : Bool) (n i : ℕ) (α h : ℝ) :=
  twinmeasure18Span (twinsides18R n h)
    (twinsides18At right h ⁻¹' twinmeasure18Bad n i α)

theorem twinread18_result (ha : 1 < α) (hh : h ∈ Ioo 0 (log n)) (right : Bool) (i : ℕ) :
    0 < twinread18L right n i α h ↔ i ∈ twinsides18Set right n α h := by
  have hs := (twinmeasure18_bad (n:=n) ha i).preimage (twinread18_cont right h).measurable
  apply twinmeasure18_result (twinsides18_pos hh) hs
  obtain ⟨d,hd,he⟩ := twinread18_local ha hh right
  refine ⟨d,hd.1,fun t ht => ?_⟩
  have hu := twinread18_at hh right (x:=t) ⟨ht.1,ht.2.trans_le hd.2⟩
  simp only [mem_preimage,twinmeasure18Bad,mem_setOf_eq,hu,he t ht,true_and]

def twinread18Index (right : Bool) (n : ℕ) (α h : ℝ) : ℤ :=
  ∑ i ∈ Finset.Icc 2 n, if 0 < twinread18L right n i α h then (i:ℤ) else 0

theorem twinread18_index (ha : 1 < α) (hh : h ∈ Ioo 0 (log n)) (right : Bool) :
    ∃ i : ℕ, 2 ≤ i ∧ i ≤ n ∧ twinsides18Set right n α h = {i} ∧
      twinread18Index right n α h = i := by
  obtain ⟨i,hl,hu,he⟩ := twinsides18_result ha hh right
  refine ⟨i,hl,hu,he,?_⟩
  simp only [twinread18Index,twinread18_result ha hh right,he,mem_singleton_iff]
  simp [hl,hu]

end Selection
