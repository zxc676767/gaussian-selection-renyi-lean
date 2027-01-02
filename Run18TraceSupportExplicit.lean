import Run18TraceSupportSizes
import Run18TraceStairProfile

/-! Write the actual support sizes in terms of strict and weak counts of transition entropies. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {ι : Type*} {F : Filter ι} {b : ι → ℝ} {u h x t y m s : ℝ}

variable {n : ℕ} {p : Fin (n+1) → ℝ} {j : Fin (n+1)}

variable {r g f : ι → ℝ} {N : ι → ℕ}

variable {a ε : ℝ} {l : ℕ}

theorem trsupp18_explicit {H : Fin (n-1) → ℝ} (ht : trstair18Profile n u h H) :
    trsupp18Sizes n u h =
      {2+(Finset.univ.filter (fun i => H i < h)).card,
       2+(Finset.univ.filter (fun i => H i ≤ h)).card} := by
  rw [trsupp18_sizes ht.1,trrank18Rows]
  dsimp only
  simp only [← Nat.add_assoc,one_add_one_eq_two]

end Selection
