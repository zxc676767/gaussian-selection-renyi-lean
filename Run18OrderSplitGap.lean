import Tail18Log

/-! A simple polynomial majorant of the exponentially small gap suffices for a uniform result on all entropies bounded away from zero. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {ι : Type*} {F : Filter ι} {b : ι → ℝ} {u h x t y m s : ℝ}

variable {n : ℕ} {p : Fin (n+1) → ℝ} {j : Fin (n+1)}

variable {r g f : ι → ℝ} {N : ι → ℕ}

variable {a ε : ℝ} {l : ℕ}

theorem ordsplit18_gap (hu : 0 < u) (hn : 0 < n) :
    tail18Gap n u ≤ 10000*u := by
  have hb : exp (-(1/(50*u))) ≤ 50*u := by
    rw [exp_neg,←one_div,div_le_iff₀ (exp_pos _),←div_le_iff₀' (by positivity : 0 < 50*u)]
    exact (le_add_of_nonneg_right zero_le_one).trans (add_one_le_exp _)
  have ht := pow_le_pow_left₀ (exp_pos _).le hb 2
  rw [sq,← Real.exp_add,show -(1/(50*u)) + -(1/(50*u)) = -(1/(25*u)) by ring] at ht
  have hv : (1:ℝ) ≤ n := by exact_mod_cast hn
  rw [tail18Gap,tail18Radius,div_le_iff₀ (by positivity)]
  calc
    _ ≤ 4*(50*u)^2 := mul_le_mul_of_nonneg_left ht (by norm_num)
    _ = 10000*u*(u*1) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hv hu.le) (by positivity)

end Selection
