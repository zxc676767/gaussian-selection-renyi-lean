import Orbit11Count

/-! Keeping one more generation never discards a previously extracted zero. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

variable {F : ℝ → ℝ} {a b x : ℝ} {j : ℕ}

theorem rootstop18_nested (F : ℝ → ℝ) (j : ℕ) (a b : ℝ) :
    orbit11Hits F j a b ⊆ orbit11Hits F (j+1) a b := by
  induction j generalizing a b with
  | zero => simp [orbit11Hits]
  | succ j ih =>
    by_cases ht : 0 < orbit11Trim F a b
    · let u := orbit11Zero F a b
      have hr (i : ℕ) : orbit11Hits F (i+1) a b =
          insert u (orbit11Hits F i a u ∪ orbit11Hits F i u b) := by
        rw [orbit11Hits,if_pos ht]
      rw [hr (j+1),hr j]
      intro x hx
      simp only [Finset.mem_insert,Finset.mem_union] at hx ⊢
      exact hx.imp_right (Or.imp (fun h => ih a _ h) (fun h => ih _ b h))
    simp [orbit11Hits,ht]

end Selection
