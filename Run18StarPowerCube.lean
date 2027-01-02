import Run18StarRatePair

/-! A cubed bound avoids any fractional powers in the probability
comparison. -/
noncomputable section
open Real Set Filter MeasureTheory ProbabilityTheory
open scoped Topology
namespace Selection

variable {n : ℕ} {p : Fin n → ℝ} {j : Fin n} {x z : ℝ}

theorem star18_e : 3 ≤ exp 1 * √(2:ℝ) := by
  have h1 : (3:ℝ)/2 ≤ exp (1/2) := by linarith only [add_one_le_exp (1/2)]
  have he : (9:ℝ)/4 ≤ exp 1 := by
    have hh := pow_le_pow_left₀ (by norm_num) h1 2
    rw [sq (exp _),←exp_add,show (1:ℝ)/2+1/2=1 by norm_num] at hh
    norm_num at hh
    exact hh
  have h2 : (4:ℝ)/3 ≤ √2 := (le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
  exact (show (3:ℝ) = 9/4*(4/3) by norm_num).trans_le
    (mul_le_mul he h2 (by norm_num) (exp_pos _).le)

theorem star18_simple (hz : 0 < z) :
    star18R (√2*z) ≤ exp (-(2*z^2)/3)/(2*z) := by
  have he : -1-(√2*z)^2/3 = -(2*z^2)/3 + -1 := by
    rw [mul_pow,sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
    ring
  rw [star18R,he,exp_add,exp_neg 1,←div_eq_mul_inv,div_div]
  apply div_le_div_of_nonneg_left (exp_pos _).le (by positivity)
  linarith only [mul_le_mul_of_nonneg_right star18_e hz.le]

theorem star18_cube (hz : 0 < z) (he : exp (-(z^2)/2) ≤ 6*z*x) :
    star18R (√2*z)^3 ≤ 162*z*x^4 := by
  have hp : 0 ≤ star18R (√2*z) := by unfold star18R; positivity
  have hh := pow_le_pow_left₀ hp (star18_simple hz) 3
  have hl : exp (-(2*z^2)/3)^3 = exp (-(z^2)/2)^4 := by
    rw [←Real.exp_nat_mul,←Real.exp_nat_mul]
    congr 1
    norm_num
    ring
  rw [div_pow,hl] at hh
  refine hh.trans ((div_le_iff₀ (by positivity : 0 < (2*z)^3)).mpr ?_)
  exact (pow_le_pow_left₀ (exp_pos _).le he 4).trans_eq (by ring)

end Selection
