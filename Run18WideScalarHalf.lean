import Run18WideScalarRoot

/-! An exact linear upper bound for the loss at the exponent three halves. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {ι : Type*} {F : Filter ι} {b : ι → ℝ} {u h x t y m s : ℝ}

variable {n : ℕ} {p : Fin (n+1) → ℝ} {j : Fin (n+1)}

variable {r g f : ι → ℝ} {N : ι → ℕ}

variable {a ε : ℝ} {l : ℕ}

theorem widescalar18_half :
    0 < exp (-horizon18Z/2) ∧ exp (-horizon18Z/2) ≤ 11/20 ∧
    1-exp (-horizon18Z)*exp (-horizon18Z/2) ≤ 6/5*centerlaw18L := by
  let v := exp (-horizon18Z/2)
  have hv : 0 < v := exp_pos _
  have he : v^2 = exp (-horizon18Z) := by
    unfold v
    rw [sq,←exp_add,add_halves]
  have hy : v^2 ≤ 3/10 := he.trans_le widescalar18_y.1
  have hl : v ≤ 11/20 := by nlinarith only [hy,hv]
  have hx : v^2 ≤ (1+v)/5 := by
    nlinarith only [hy,mul_le_mul_of_nonneg_left hl hv.le]
  refine ⟨hv,hl,?_⟩
  change 1-exp (-horizon18Z)*v ≤ _
  rw [centerlaw18L,←he]
  linarith only [mul_le_mul_of_nonneg_left hx
    (show 0 ≤ 1-v by linarith only [hl])]

end Selection
