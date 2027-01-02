import Run18StarPowerWindow

/-! Separate dimension, exponential decay and polynomial weights. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n : ℕ} {k a r u d : ℝ}

def star18Margin (a r : ℝ) := 8-12*a-6*r

theorem star18_decay_exp (k a r : ℝ) :
    exp (a*k)^12 * exp (-k)^8 / (exp (-k)^r)^6 =
      exp (-star18Margin a r*k) := by
  rw [Real.rpow_def_of_pos (exp_pos _),log_exp,←exp_nat_mul,←exp_nat_mul,
    ←exp_nat_mul,←exp_add,←exp_sub]
  congr 1
  unfold star18Margin
  norm_num
  ring

theorem star18_decay_eq (k a r u : ℝ) (q : ℕ) :
    (k^q)^6 * (52488 * exp (a*k)^12 * (u*exp (-k))^8 * k) / (exp (-k)^r)^6 =
      52488*u^8 * (k^(q*6+1) * exp (-star18Margin a r*k)) := by
  rw [←star18_decay_exp k a r,mul_pow u, pow_succ k (q*6), pow_mul k q 6]
  ring

theorem star18_decay_bound (hk : 0 ≤ k) (hn : (n:ℝ) ≤ exp (a*k)) (r : ℝ) (q : ℕ)
    (hd : d^6 ≤ 52488 * (n:ℝ)^12 * (u*exp (-k))^8 * k) :
    (k^q * d / (exp (-k)^r))^6 ≤
      52488*u^8 * (k^(q*6+1) * exp (-star18Margin a r*k)) := by
  rw [←star18_decay_eq k a r u q,div_pow,mul_pow]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine hd.trans ?_
  apply mul_le_mul_of_nonneg_right _ hk
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hn 12) (by norm_num)

end Selection
