import Run18QuantileLawRatio

/-! Algebraic relations that turn the Mills estimates into the
exact limiting coefficients. -/
noncomputable section
open Real Set Filter MeasureTheory ProbabilityTheory
open scoped Topology
namespace Selection

variable {k x : ℝ}

theorem quant18_hazard (k : ℝ) :
    (√(quant18Ratio k))⁻¹ = √k * quant18Slope k := by
  rw [quant18Ratio,sqrt_div (sq_nonneg _),sqrt_sq (quant18_positive _).le,
    inv_div,sqrt_mul (by norm_num : (0:ℝ) ≤ 2),quant18Slope,mul_comm (√2),mul_div_assoc]

theorem quant18_x_scale (hk : 0 < k) :
    quant18X k / √k =
      -2 * (quant18Y k / quant18H k) / (√k * quant18Slope k) := by
  have hh := quant18_positive k
  have hs := sqrt_pos.mpr hk
  have hr : 0 < √(2:ℝ) := by positivity
  unfold quant18X quant18Slope
  field_simp
  have he := congrArg (fun u : ℝ => u * quant18Y k * quant18H k * √k)
    (sq_sqrt (by norm_num : (0:ℝ) ≤ 2))
  dsimp only at he
  linarith only [he]

theorem quant18_curve_scale (k : ℝ) :
    (√k)^3 * quant18Curve k =
      (-1/2) * (√k * quant18Slope k)^3 * (1 - millsV (quant18Y k)) := by
  have hh := quant18_positive k
  unfold quant18Curve quant18Slope
  rw [millsV,sub_sub_cancel]
  change _ = _ * (millsL (quant18Y k) * quant18H k)
  rw [mul_pow,div_pow,pow_succ (√2) 2,sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  field_simp
  ring

end Selection
