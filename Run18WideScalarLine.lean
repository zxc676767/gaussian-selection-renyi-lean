import Run18WideScalarHalf

/-! An exponential tangent at the exponent three halves and a linear bound on the residual over the closed middle interval. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {ι : Type*} {F : Filter ι} {b : ι → ℝ} {u h x t y m s : ℝ}

variable {n : ℕ} {p : Fin (n+1) → ℝ} {j : Fin (n+1)}

variable {r g f : ι → ℝ} {N : ι → ℕ}

variable {a ε : ℝ} {l : ℕ}

theorem widescalar18_line (hl : 7/10 ≤ x) (hr : x ≤ 11/10) :
    1-exp (-(horizon18Z*(1+x^2))) ≤ centerlaw18L*(6/5+(x-7/10)/2) := by
  let v := exp (-horizon18Z/2)
  have hy := widescalar18_y.2.2
  have hv : v ≤ 11/20 := widescalar18_half.2.1
  have hp : 0 < v := exp_pos _
  have ht : v*(x^2-1/2) ≤ x-7/10 := by
    calc
      _ ≤ v*(18/10*(x-7/10)) := mul_le_mul_of_nonneg_left
        (by nlinarith only [mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hr)]) hp.le
      _ ≤ 11/20*(18/10*(x-7/10)) := mul_le_mul_of_nonneg_right hv
        (by linarith only [hl])
      _ ≤ _ := by linarith only [hl]
  have he := mul_le_mul_of_nonneg_left (add_one_le_exp (-horizon18Z*(x^2-1/2)))
    (mul_pos (exp_pos (-horizon18Z)) hp).le
  have hx : exp (-horizon18Z)*v*exp (-horizon18Z*(x^2-1/2)) =
      exp (-(horizon18Z*(1+x^2))) := by
    unfold v
    rw [←exp_add,←exp_add]
    congr 1
    ring
  rw [hx] at he
  have hq : 1-exp (-horizon18Z)*v ≤ 6/5*centerlaw18L := widescalar18_half.2.2
  linarith only [he,hq,mul_le_mul_of_nonneg_left ht centerlaw18_pos.le,
    congrArg (fun y => y*(v*(x^2-1/2))) hy]

end Selection
