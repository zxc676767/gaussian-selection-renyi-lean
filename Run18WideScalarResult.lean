import Run18WideScalarLine

/-! Strict separation of the normalized large-support lower bound from the binary upper bound. The capped endpoint uses only the trivial deficit estimate. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {ι : Type*} {F : Filter ι} {b : ι → ℝ} {u h x t y m s : ℝ}

variable {n : ℕ} {p : Fin (n+1) → ℝ} {j : Fin (n+1)}

variable {r g f : ι → ℝ} {N : ι → ℕ}

variable {a ε : ℝ} {l : ℕ}

def widescalar18A (x : ℝ) := if x < 11/10 then 1-exp (-(horizon18Z*(1+x^2))) else 1

theorem widescalar18_strict (hx : x ∈ Icc (7/10:ℝ) (11/10)) :
    2*widescalar18A x < centerlaw18L*(√2*x+√2) := by
  have hq : (24:ℝ)/17 < √2 := (lt_sqrt (by norm_num)).mpr (by norm_num)
  unfold widescalar18A
  split_ifs with hr
  · have ht : 2*(6/5+(x-7/10)/2) < √2*x+√2 := by
      nlinarith only [hx.1,hq,mul_nonneg (sub_nonneg.mpr hq.le) (sub_nonneg.mpr hx.1)]
    linarith only [widescalar18_line hx.1 hx.2,mul_lt_mul_of_pos_left ht centerlaw18_pos]
  have he := le_antisymm hx.2 (le_of_not_gt hr)
  rw [he]
  have hl := widescalar18_y.2.1
  nlinarith only [mul_le_mul hl hq.le (by norm_num) centerlaw18_pos.le]

theorem widescalar18_result (hx : x ∈ Icc (7/10:ℝ) (11/10)) (hs : 0 < s)
    (hh : m*centerlaw18L ≤ s*widescalar18A x)
    (hw : s*(√2*x+√2) ≤ 2*m) : False := by
  linarith only [hh,mul_le_mul_of_nonneg_right hw centerlaw18_pos.le,
    mul_lt_mul_of_pos_left (widescalar18_strict hx) hs]

end Selection
