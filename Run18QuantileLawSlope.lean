import Run18QuantileLawInverse

/-! First and second derivatives of the normal inverse tail on the
logarithmic scale. -/
noncomputable section
open Real Set Filter MeasureTheory ProbabilityTheory
open scoped Topology
namespace Selection

variable {k x : ℝ}

def quant18Slope (k : ℝ) := √2 / quant18H k

def quant18Curve (k : ℝ) := -√2 * millsL (quant18Y k) / (quant18H k)^2

theorem quant18_positive (k : ℝ) : 0 < quant18H k := gaussianOmega_pos _

theorem quant18_h_d (hk : 0 < k) :
    HasDerivAt quant18H (millsL (quant18Y k)) k := by
  have hd := (gaussianOmega_deriv (quant18Y k)).comp k (quant18_d hk)
  change HasDerivAt quant18H (-(quant18Y k+quant18H k)*quant18H k*(-quant18H k)⁻¹) k at hd
  convert hd using 1
  change quant18Y k + quant18H k = _
  rw [inv_neg,neg_mul,neg_mul_neg,mul_assoc,mul_inv_cancel₀ (quant18_positive k).ne',mul_one]

theorem quant18_x_d (hk : 0 < k) : HasDerivAt quant18X (quant18Slope k) k := by
  have hd := (quant18_d hk).const_mul (-√2)
  simpa only [quant18X,quant18Slope,inv_neg,neg_mul_neg,div_eq_mul_inv] using hd

theorem quant18_slope_d (hk : 0 < k) :
    HasDerivAt quant18Slope (quant18Curve k) k := by
  have hd := (hasDerivAt_const k (√2 : ℝ)).div (quant18_h_d hk) (quant18_positive k).ne'
  simpa only [quant18Slope,quant18Curve,zero_mul,zero_sub,neg_mul] using hd

theorem quant18_curve_neg (k : ℝ) : quant18Curve k < 0 :=
  div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by norm_num) (millsL_pos _))
    (pow_pos (quant18_positive _) _)

end Selection
