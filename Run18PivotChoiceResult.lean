import Run18PivotChoiceZero

/-! The prescribed scan requires at most n squared quadratic evaluations, including singular forms with a vanishing diagonal. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

variable {B : PivotForm18 n} {v : Fin n → ℝ}

theorem pivotchoice18_length (n : ℕ) : (pivotchoice18List n).length = n*n := by
  have he (l : List (Fin n)) :
      (l.flatMap fun i => (List.finRange n).map fun j =>
        pivotchoice18Unit i + pivotchoice18Unit j).length = l.length*n := by
    induction l with
    | nil => simp
    | cons a l ih => simp only [List.flatMap_cons,List.length_append,List.length_map,
        List.length_finRange,ih,List.length_cons,Nat.add_mul,one_mul,add_comm]
  simpa only [pivotchoice18List,List.length_finRange] using he (List.finRange n)

theorem pivotchoice18_result (hb : PivotForm18Sym B) :
    (pivotchoice18Pick B = none ↔ ∀ x y, B x y = 0) ∧
    (∀ v, pivotchoice18Pick B = some v → B v v ≠ 0) ∧ (pivotchoice18List n).length = n*n := by
  refine ⟨⟨pivotchoice18_zero hb,?_⟩,fun _ h => pivotchoice18_some h,pivotchoice18_length _⟩
  intro hz
  cases hp : pivotchoice18Pick B with
  | none => rfl
  | some v => exact (pivotchoice18_some hp (hz v v)).elim

end Selection
