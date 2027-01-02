import Run18TwinLagArea
import Run18TwinJumpIndex
import Run18TwinMeasureResult

/-! The one-sided duration with the actual clipped costs is positive exactly at the adjacent index. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

open MeasureTheory
variable {x y a b : ℝ} {i j r : ℕ} {s : Set ℝ}
variable {right : Bool} [NeZero n]

def twinlag18B (right : Bool) (n : ℕ) (h : ℝ) := if right then log n - h else h

def twinlag18T (right : Bool) (n i : ℕ) (α h : ℝ) :=
  orbit12Length {x ∈ Ioo 0 (twinlag18B right n h) | twinlag18Area right n i α h x = 0}

omit [NeZero n] in
theorem twinlag18_pos (hh : h ∈ Ioo 0 (log n)) (right : Bool) :
    0 < twinlag18B right n h := by
  rw [twinlag18B]
  split
  · exact sub_pos.mpr hh.2
  exact hh.1

theorem twinlag18_result (ha : 1 < α) (hh : h ∈ Ioo 0 (log n)) (right : Bool) (i : ℕ) :
    0 < twinlag18T right n i α h ↔ i = twinjump18J right n α h := by
  let S := {t | i ∉ Orbit11Supports false n α (twinsides18At right h t)}
  have hs : MeasurableSet S := by
    have hm := (twindeficit18_result (n:=n) ha i).comp (twinread18_cont right h).measurable
    simpa only [Function.comp_apply,twindeficit18_zero ha,S,compl_setOf] using
      (measurableSet_eq_fun hm (measurable_const (a:=(0:ℝ)))).compl
  have he : twinlag18T right n i α h = twinmeasure18Span (twinlag18B right n h) S := by
    rw [twinlag18T,twinmeasure18Span]
    congr 1
    ext x
    simp only [mem_setOf_eq,twinlag18_zero ha,twinmeasure18_zero hs]
    rfl
  rw [he]
  apply twinmeasure18_result (twinlag18_pos hh right) hs
  obtain ⟨d,hd,hv⟩ := twinread18_local ha hh right
  refine ⟨d,hd.1,fun t ht => ?_⟩
  simp only [S,mem_setOf_eq,hv t ht,(twinjump18_index ha hh right).2.2,mem_singleton_iff]

end Selection
