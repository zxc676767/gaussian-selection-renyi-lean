import Run18PivotFormProjection

/-! A finite ordered list of at most n squared trials includes twice every basis vector as well as all pair sums. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

variable {B : PivotForm18 n} {v : Fin n → ℝ}

def pivotchoice18Unit (i : Fin n) : Fin n → ℝ := Pi.single i 1

def pivotchoice18List (n : ℕ) :=
  (List.finRange n).flatMap fun i =>
    (List.finRange n).map fun j => pivotchoice18Unit i + pivotchoice18Unit j

def pivotchoice18Find (B : PivotForm18 n) : List (Fin n → ℝ) → Option (Fin n → ℝ)
  | [] => none
  | x :: xs => if B x x = 0 then pivotchoice18Find B xs else some x

def pivotchoice18Pick (B : PivotForm18 n) :=
  pivotchoice18Find B (pivotchoice18List n)

theorem pivotchoice18_mem (i j : Fin n) :
    pivotchoice18Unit i + pivotchoice18Unit j ∈ pivotchoice18List n := by
  refine List.mem_flatMap.mpr ⟨i,by simp,?_⟩
  exact List.mem_map.mpr ⟨j,by simp,rfl⟩

theorem pivotchoice18_some {xs : List (Fin n → ℝ)} (h : pivotchoice18Find B xs = some v) :
    B v v ≠ 0 := by
  induction xs with
  | nil => simp [pivotchoice18Find] at h
  | cons x xs ih =>
    rw [pivotchoice18Find] at h
    split at h
    · exact ih h
    next hx =>
      rw [← Option.some.inj h]
      exact hx

theorem pivotchoice18_none {xs : List (Fin n → ℝ)} (h : pivotchoice18Find B xs = none) :
    ∀ x ∈ xs, B x x = 0 := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [pivotchoice18Find] at h
    split at h
    next hx =>
      intro y hy
      rcases List.mem_cons.mp hy with rfl|hy
      · exact hx
      exact ih h y hy
    contradiction

end Selection
