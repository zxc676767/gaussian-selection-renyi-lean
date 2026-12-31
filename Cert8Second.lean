import Cert8Node001
import Cert8FirstColumn
import Rank8Grid

/-! Both completed angular columns are discharged before the remaining tests. -/
namespace Selection

theorem cert8_second_residual (i : Fin 31) : Cert8TightNode i ⟨1,by decide⟩ :=
  cert8_evaluator i _ (cert8_column_001 i)

def Cert8Pending (j : Fin 382) : Prop := Cert8TailCheck j.succ

theorem cert8_tail_cover (h : ∀ j, Cert8Pending j) :
    Cert8IntegerChecks := by
  intro i j
  cases j using Fin.cases with
  | zero => exact cert8_first_column i
  | succ j =>
    cases j using Fin.cases with
    | zero => exact cert8_column_001 i
    | succ j => exact h j i

theorem cert8_actual (h : ∀ j, Cert8Pending j) : Cert8Tight :=
  fun i j => cert8_evaluator i j (cert8_tail_cover h i j)

theorem cert8_remaining (h : ∀ j, Cert8Pending j) : zoneCoeff31 :=
  cert8_original (cert8_actual h)

theorem cert8_grid_remaining (h : ∀ j, Cert8Pending j) : RankGrid :=
  rank_grid (Or.inl (cert8_actual h))

end Selection
