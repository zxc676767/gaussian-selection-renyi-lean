import Run18RootTableIndex
import Orbit11All

/-! Retain every index whose scalar value is best among the finite candidates. Both comparisons are weak, so ties survive. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

variable {upper : Bool} {p : Fin n → ℝ}

open Classical in
def rootselect18Index (upper : Bool) (n : ℕ) (α h : ℝ) : Finset (Orbit11Index n) :=
  let C := roottable18Index upper n α h
  C.filter fun I => if upper then ∀ J ∈ C, J.cost α h ≤ I.cost α h
                    else ∀ J ∈ C, I.cost α h ≤ J.cost α h

theorem rootselect18_min (ha : 1 < α) (I : Orbit11Index n) :
    I ∈ rootselect18Index false n α h ↔
      I.allowed false α h ∧ IsMinOn (Orbit11Index.cost α h) {J | J.allowed false α h} I := by
  classical
  simp only [rootselect18Index,Finset.mem_filter,roottable18_index ha,Bool.false_eq_true,
    if_false,isMinOn_iff,Set.mem_setOf_eq]

theorem rootselect18_max (ha : 1 < α) (I : Orbit11Index n) :
    I ∈ rootselect18Index true n α h ↔
      I.allowed true α h ∧ IsMaxOn (Orbit11Index.cost α h) {J | J.allowed true α h} I := by
  classical
  simp only [rootselect18Index,Finset.mem_filter,roottable18_index ha,if_true,
    isMaxOn_iff,Set.mem_setOf_eq]

end Selection
