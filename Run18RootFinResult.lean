import Run18RootFinOne

/-! Every admissible multiplicity row has finitely many normalized roots, whether or not they are globally optimal. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

theorem rootfin18_result {upper : Bool} (ha : 1 < α)
    (hr : Orbit11Row upper k l m) (h : ℝ) :
    {u : ℝ | Orbit11Root k l m α h u}.Finite := by
  rcases Nat.eq_zero_or_pos l with rfl|hl
  · exact rootfin18_pair k m α h
  apply rootfin18_singleton ha _ h
  cases upper
  · simp only [Orbit11Row,Bool.false_eq_true,if_false] at hr
    exact Or.inl (hr.2 hl).1
  simp only [Orbit11Row,if_true] at hr
  exact Or.inr (Or.inl (by omega))

end Selection
