import Run18TailWidthBase

/-! One leader and n followers at the physical mass ρ y. No entropy constraint is imposed at this stage. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {ι : Type*} {F : Filter ι} {b : ι → ℝ} {u h x t y m s : ℝ}

variable {n : ℕ} {p : Fin (n+1) → ℝ} {j : Fin (n+1)}

variable {r g f : ι → ℝ} {N : ι → ℕ}

variable {a ε : ℝ} {l : ℕ}

def tailcurve18P (n : ℕ) (u y : ℝ) : Fin (n+1) → ℝ :=
  Fin.cons (1-(n:ℝ)*(centerlaw18R u*y)) (fun _ => centerlaw18R u*y)

def tailcurve18Range (n : ℕ) (u : ℝ) : Set ℝ :=
  {y | 0 < y ∧ (n:ℝ)*(centerlaw18R u*y) < 1/2}

theorem tailcurve18_zero (n : ℕ) (u y : ℝ) :
    tailcurve18P n u y 0 = 1-(n:ℝ)*(centerlaw18R u*y) := by
  simp [tailcurve18P]

theorem tailcurve18_succ (u y : ℝ) (i : Fin n) :
    tailcurve18P n u y i.succ = centerlaw18R u*y := by
  simp [tailcurve18P]

theorem tailcurve18_law (hy : y ∈ tailcurve18Range n u) : Law (tailcurve18P n u y) := by
  constructor
  · intro i
    cases i using Fin.cases with
    | zero => rw [tailcurve18_zero]; linarith only [hy.2]
    | succ i => rw [tailcurve18_succ]; exact (mul_pos (centerlaw18_radius _) hy.1).le
  rw [Fin.sum_univ_succ,tailcurve18_zero]
  simp only [tailcurve18_succ,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  ring

end Selection
