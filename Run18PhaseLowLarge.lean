import Rank8Rate

/-! For a sufficiently large radius the log-score lower bound forces the leading power gap to dominate the stationary correction by a factor of four. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

variable {x y a b c v e K L M β H : ℝ}

def phaselow18D (β : ℝ) := 8 / (β * rankMean 1)

theorem phaselow18_large (hβ : 0 < β) (hb : 0 < b) (ha : b < a) (hc : 0 < c)
    (hu : 0 < u) (hs : u < 1/8) (hd : phaselow18D β ≤ d)
    (hr : rankMean 1 * (u*d) ≤ log (a/b)) :
    4*u * (a^β-c^β) < a^β-b^β := by
  have ht : 0 < rankMean 1 := rankMean_pos (by norm_num)
  have hp := hb.trans ha
  have hk := (div_le_iff₀ (mul_pos hβ ht)).mp hd
  have hx : 8*u ≤ log ((a/b)^β) := by
    rw [Real.log_rpow (div_pos hp hb)]
    calc
      8*u ≤ d*(β*rankMean 1)*u := mul_le_mul_of_nonneg_right hk hu.le
      _ = β*(rankMean 1*(u*d)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hr hβ.le
  have h : 1+8*u ≤ exp (log ((a/b)^β)) :=
    (add_le_add_left hx 1).trans (by rw [add_comm]; exact Real.add_one_le_exp _)
  rw [Real.exp_log (by positivity),Real.div_rpow hp.le hb.le,
    le_div_iff₀ (by positivity : 0 < b^β)] at h
  have hm : 1 < (1-4*u)*(1+8*u) := by nlinarith
  have hy : b^β < (1-4*u)*a^β := by
    calc
      _ = 1*b^β := (one_mul _).symm
      _ < (1-4*u)*(1+8*u)*b^β := mul_lt_mul_of_pos_right hm (by positivity)
      _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left h (by linarith)
  have hz : 0 < u*c^β := by positivity
  linarith

end Selection
