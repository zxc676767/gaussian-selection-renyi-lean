import Run18RootFullWin
import Orbit11Winners

/-! For a listed index, membership in the table of winners is equivalent to optimality of its law. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

variable {upper : Bool}

theorem signrows18_best [NeZero n] (ha : 1 < α) (hh : h ∈ Icc 0 (log n))
    (I : Orbit11Index n) (hi : I ∈ rootfull18Index upper n α h) :
    I ∈ rootfull18Win upper n α h ↔ Orbit11Opt upper α h (I.law α h) := by
  rw [rootfull18_index ha,roottable18_index ha] at hi
  obtain ⟨hp,he,_⟩ := I.feasible ha hi
  rw [rootfull18_win ha,Orbit11Opt]
  cases upper
  · rw [rootselect18_min ha,if_neg (by decide),and_iff_right hi,and_iff_right hp,
      and_iff_right he,I.min_cost_iff ha hh hi]
  rw [rootselect18_max ha,if_pos rfl,and_iff_right hi,and_iff_right hp,
    and_iff_right he,I.max_cost_iff ha hh hi]

end Selection
