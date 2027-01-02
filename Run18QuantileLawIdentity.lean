import Run18QuantileLawSlope

/-! Exact logarithmic identities. The correction to the expansion
of the product of the threshold and its hazard is isolated explicitly. -/
noncomputable section
open Real Set Filter MeasureTheory ProbabilityTheory
open scoped Topology
namespace Selection

variable {k x : ℝ}

theorem quant18_density (hk : 0 < k) :
    exp (-k) * quant18H k =
      (√(2*π))⁻¹ * exp (-(quant18Y k)^2/2) := by
  rw [←quant18_cdf hk,quant18H,gaussianPhi_mul_omega]
  simp only [gaussianPDFReal,NNReal.coe_one,mul_one,sub_zero]

theorem quant18_log (hk : 0 < k) :
    2*k = (quant18Y k)^2 + log (2*π) + 2*log (quant18H k) := by
  have he := congrArg log (quant18_density hk)
  have hp : 0 < 2*π := by positivity
  rw [Real.log_mul (exp_pos _).ne' (quant18_positive k).ne',log_exp,
    Real.log_mul (by positivity) (exp_pos _).ne',Real.log_inv,Real.log_sqrt hp.le,
    log_exp] at he
  linarith only [he]

def quant18Ratio (k : ℝ) := (quant18H k)^2 / (2*k)

theorem quant18_ratio_log (hk : 0 < k) :
    log (quant18Ratio k) = 2*log (quant18H k) - log (2*k) := by
  have hh := quant18_positive k
  rw [quant18Ratio,Real.log_div (by positivity) (by positivity),Real.log_pow]
  norm_num

theorem quant18_identity (hk : 0 < k) :
    quant18X k * (quant18H k / √2) - (2*k - log (4*π*k) + 1) =
      -log (quant18Ratio k) - millsV (quant18Y k) - (millsL (quant18Y k))^2 := by
  have hz : quant18X k * (quant18H k/√2) = -quant18Y k * quant18H k := by
    unfold quant18X
    rw [neg_mul,neg_mul,neg_mul,mul_assoc,mul_left_comm, mul_div_cancel₀ _
      (by positivity : √(2:ℝ) ≠ 0)]
  rw [hz,quant18_ratio_log hk,show 4*π*k = 2*π*(2*k) by ring,
    Real.log_mul (by positivity) (by positivity)]
  have hs := quant18_log hk
  unfold quant18H at hs
  unfold millsV millsL quant18H
  linarith only [hs]

end Selection
