import StripRatio

/-! Horizontal bounds and nonvanishing of the entire normal CDF. -/
noncomputable section
open ProbabilityTheory
namespace Selection

def stripPdf (z : ℂ) :=
  (((Real.sqrt (2*Real.pi))⁻¹ : ℝ) : ℂ) * Complex.exp (-z^2/2)

def stripPhi (z : ℂ) := stripPdf z * stripJet z

theorem stripPdf_real (t : ℝ) : stripPdf t = gaussianPDFReal 0 1 t := by
  unfold stripPdf gaussianPDFReal
  simp only [NNReal.coe_one,mul_one,sub_zero,Complex.ofReal_mul,Complex.ofReal_exp,
    Complex.ofReal_div,Complex.ofReal_neg,Complex.ofReal_pow,Complex.ofReal_ofNat]

theorem stripPhi_real (t : ℝ) : stripPhi t = gaussianPhi t := by
  rw [stripPhi,stripPdf_real]
  exact (strip_real_jet t).1

theorem stripPhi_diff : Differentiable ℂ stripPhi := by
  have h := stripJet_diff
  unfold stripPhi stripPdf
  exact Differentiable.mul (by fun_prop) h

theorem stripPdf_norm (z : ℂ) :
    ‖stripPdf z‖ = Real.exp (z.im^2/2)*gaussianPDFReal 0 1 z.re := by
  have he : (-z^2/2).re = z.im^2/2 + -z.re^2/2 := by
    rw [div_eq_mul_inv,pow_two]
    simp [Complex.mul_re,Complex.mul_im]
    ring
  have hc : 0 < (Real.sqrt (2*Real.pi))⁻¹ := by positivity
  rw [stripPdf,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hc,
    Complex.norm_eq_abs (Complex.exp _),Complex.abs_exp,he,Real.exp_add]
  unfold gaussianPDFReal
  simp only [NNReal.coe_one,mul_one,sub_zero]
  ring

theorem stripPhi_nonzero (z : ℂ) (hz : |z.im| ≤ 1.21) : stripPhi z ≠ 0 := by
  apply mul_ne_zero _ (strip_jet_ne z (by linarith))
  apply norm_pos_iff.mp
  rw [stripPdf_norm]
  exact mul_pos (Real.exp_pos _) (gaussianPDFReal_pos _ _ _ one_ne_zero)

theorem stripPhi_bound (z : ℂ) (hz : |z.im| ≤ 1.21) :
    ‖stripPhi z‖ ≤ Real.exp (z.im^2/2) := by
  rw [stripPhi,norm_mul,stripPdf_norm,mul_assoc]
  exact mul_le_of_le_one_right (Real.exp_pos _).le
    ((strip_jet_bound z (by linarith)).2.1.trans (gaussianPhi_le_one _))

end Selection
