import Run18QuantileLawInverse

/-! Differentiate the single-tail contribution at strictly interior
probabilities. -/
noncomputable section
open Real Set Filter MeasureTheory ProbabilityTheory
open scoped Topology
namespace Selection

variable {k x : ℝ}

def quant18P (p : ℝ) := quant18Y (-log p)

def quant18W (p : ℝ) := √2 * bin18G p

theorem quant18_p_cdf (hx : x ∈ Ioo (0:ℝ) 1) : gaussianPhi (quant18P x) = x := by
  rw [quant18P,quant18_cdf (neg_pos.mpr (log_neg hx.1 hx.2)),neg_neg,exp_log hx.1]

theorem quant18_p_d (hx : x ∈ Ioo (0:ℝ) 1) :
    HasDerivAt quant18P (gaussianPDFReal 0 1 (quant18P x))⁻¹ x := by
  have hc : ContinuousAt quant18P x :=
    (quant18_cont (neg_pos.mpr (log_neg hx.1 hx.2))).comp (f := fun y => -log y)
      (continuousAt_log hx.1.ne').neg
  apply HasDerivAt.of_local_left_inverse hc (gaussianPhi_deriv _)
    (gaussianPDFReal_pos _ _ _ one_ne_zero).ne'
  filter_upwards [Ioo_mem_nhds hx.1 hx.2] with p hp using quant18_p_cdf hp

theorem quant18_formula (hx : x ∈ Ioo (0:ℝ) 1) :
    bin18G x = gaussianPDFReal 0 1 (quant18P x) := by
  exact (congrArg bin18G (quant18_p_cdf hx).symm).trans (bin18_profile _)

theorem quant18_binary_d (hx : x ∈ Ioo (0:ℝ) 1) :
    HasDerivAt bin18G (-quant18P x) x := by
  have hd := (standardPDF_deriv (quant18P x)).comp x (quant18_p_d hx)
  rw [mul_assoc,mul_inv_cancel₀ (gaussianPDFReal_pos _ _ _ one_ne_zero).ne',mul_one] at hd
  apply hd.congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds hx.1 hx.2] with p hp using quant18_formula hp

theorem quant18_w_d (hx : x ∈ Ioo (0:ℝ) 1) :
    HasDerivAt quant18W (quant18X (-log x)) x := by
  simpa only [quant18W,quant18X,quant18P,mul_neg,neg_mul] using
    (quant18_binary_d hx).const_mul (√2)

end Selection
