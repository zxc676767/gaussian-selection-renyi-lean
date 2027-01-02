import Run18WinningSystem

/-! Exponential tangent inequalities convert the multiplier into the
reciprocal of a logarithmic secant even when both head masses coalesce. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection


variable {a y b d t : ℝ}

theorem threshold18_tangent (ha : 0 < a) (hy : 0 < y) (b : ℝ) :
    y^b * (b*(log a - log y)) ≤ a^b - y^b := by
  rw [Real.rpow_def_of_pos ha,Real.rpow_def_of_pos hy]
  have h := mul_le_mul_of_nonneg_left
    (Real.add_one_le_exp (b*(log a - log y))) (exp_pos (log y*b)).le
  rw [← exp_add,show log y*b + b*(log a-log y) = log a*b by ring] at h
  linarith only [h]

theorem threshold18_price (ha : 0 < a) (hy : 0 < y) (hb : 0 < b)
    (hd : 0 < d) (ht : 0 < t) (he : d = t*(a^b-y^b)) :
    y^b * ((log a-log y)/d) ≤ 1/(b*t) ∧
    1/(b*t) ≤ a^b * ((log a-log y)/d) := by
  have h1 := threshold18_tangent ha hy b
  have h2 := threshold18_tangent hy ha b
  rw [← mul_div_assoc,← mul_div_assoc]
  constructor
  · rw [div_le_div_iff₀ hd (mul_pos hb ht)]
    linarith only [he,mul_le_mul_of_nonneg_right h1 ht.le]
  rw [div_le_div_iff₀ (mul_pos hb ht) hd]
  linarith only [he,mul_le_mul_of_nonneg_right h2 ht.le]

end Selection
