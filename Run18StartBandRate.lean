import Run18LowEndsResult

/-! A direct exponential lower bound turns the small-entropy test into a closed input inequality. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

variable {x y a b : ℝ}

theorem startband18_rate (hx : 0 < x) : exp (x/2) ≤ min12J x := by
  have he := self_le_sinh_iff.mpr (show 0 ≤ x/2 by positivity)
  rw [sinh_eq] at he
  have hf := mul_le_mul_of_nonneg_left he (exp_pos (x/2)).le
  rw [min12J,le_div_iff₀ hx]
  have h₁ : exp (x/2)*exp (x/2) = exp x := by
    rw [← exp_add,add_halves]
  have h₂ : exp (x/2)*exp (-(x/2)) = 1 := by
    rw [← exp_add,add_neg_cancel,exp_zero]
  linarith

def startband18D (n : ℕ) := 2 + 2*(2+√(2*log (↑(n-1 : ℕ):ℝ)))

def startband18T (n : ℕ) (a : ℝ) := max 1 (2*log (startband18D n)/(a-1))

def startband18H (n : ℕ) (a : ℝ) := log (1+exp (-(startband18T n a)))

theorem startband18_unit (n : ℕ) (a : ℝ) :
    startband18H n a ∈ Ioo (0:ℝ) (log 2) := by
  have hp : 0 < startband18T n a := zero_lt_one.trans_le (le_max_left _ _)
  have hl := exp_lt_one_iff.mpr (neg_neg_of_pos hp)
  exact ⟨log_pos (by linarith [exp_pos (-(startband18T n a))]),
    log_lt_log (by positivity) (by linarith)⟩

end Selection
