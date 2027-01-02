import Run18RateWidthSum

/-! Strict tangent inequality for the linear correction, including its value at zero. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {ι : Type*} {F : Filter ι} {b : ι → ℝ} {u h x t y m s : ℝ}

variable {n : ℕ} {p : Fin (n+1) → ℝ} {j : Fin (n+1)}

variable {r g f : ι → ℝ} {N : ι → ℕ}

variable {a ε : ℝ} {l : ℕ}

theorem rateslope18_tangent (hy : 0 < y) (hx : 0 ≤ x) (hne : x ≠ y) :
    ratecost18P x < ratecost18P y - log y * (x-y) := by
  rcases hx.eq_or_lt with hx|hx
  · subst x
    rw [ratecost18_zero,ratecost18P]
    linarith
  have h := Real.log_lt_sub_one_of_pos (div_pos hy hx)
    (fun he => hne ((div_eq_one_iff_eq hx.ne').mp he).symm)
  rw [Real.log_div hy.ne' hx.ne'] at h
  have hh := mul_lt_mul_of_pos_right h hx
  rw [sub_mul (y/x) 1 x,div_mul_cancel₀ _ hx.ne'] at hh
  rw [ratecost18P,ratecost18P]
  linarith

theorem rateslope18_bound (hy : 0 < y) (hx : 0 ≤ x) :
    ratecost18P x ≤ ratecost18P y - log y * (x-y) := by
  by_cases he : x = y
  · simp [he]
  exact (rateslope18_tangent hy hx he).le

end Selection
