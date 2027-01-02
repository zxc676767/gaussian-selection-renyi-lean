import Run18StarPowerProbability

/-! A power estimate with an explicit constant, uniform over the
probability simplex. The hypothesis on x only uses one Gaussian cdf
value at a fixed numerical argument. -/
noncomputable section
open Real Set Filter MeasureTheory ProbabilityTheory
open scoped Topology
namespace Selection

variable {n : ℕ} {p : Fin n → ℝ} {j : Fin n} {x z : ℝ}

theorem star18_log_weight (hx : 0 < x) :
    x^8 * (-log x) ≤ 2 * (x^((5:ℝ)/4))^6 := by
  have h : -log x ≤ 2*exp (-log x/2) := by
    linarith only [add_one_le_exp (-log x/2)]
  have he : x^8 * exp (-log x/2) = (x^((5:ℝ)/4))^6 := by
    rw [rpow_def_of_pos hx,←exp_nat_mul]
    conv_lhs =>
      lhs
      rw [←exp_log hx,←exp_nat_mul]
    rw [←exp_add]
    congr 1
    norm_num
    ring
  rw [←he,mul_left_comm 2]
  exact mul_le_mul_of_nonneg_left h (by positivity)

theorem star18_holder [NeZero n] (hp : Law p) (hx : 0 < x)
    (hu : x ≤ gaussianPhi (-1)) (hj : 1-p j ≤ x) {r : ℝ} (hr : star18Pairs p j ≤ r) :
    star18Cost p j - gaussianWidth p ≤ 7 * r * x^((5:ℝ)/4) := by
  have hr0 : 0 ≤ r := le_trans (by unfold star18Pairs; positivity : 0 ≤ star18Pairs p j) hr
  have h := star18_probability hp hx hu hj hr
  have h6 : (star18Cost p j - gaussianWidth p)^6 ≤ (7 * r * x^((5:ℝ)/4))^6 := by
    refine h.trans ?_
    rw [mul_assoc (52488 * r^6)]
    refine (mul_le_mul_of_nonneg_left (star18_log_weight hx) (by positivity)).trans ?_
    have hh := mul_le_mul_of_nonneg_right (show (52488:ℝ)*2 ≤ 7^6 by norm_num)
      (show 0 ≤ r^6 * (x^((5:ℝ)/4))^6 by positivity)
    linarith only [hh]
  exact le_of_not_gt fun hl => (not_lt_of_ge h6) (pow_lt_pow_left₀ hl (by positivity)
    (by decide : (6:ℕ) ≠ 0))

end Selection
