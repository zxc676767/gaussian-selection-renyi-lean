import Run18RareTail

/-! A one-unit interval gives an explicit lower bound for a Gaussian tail. -/
noncomputable section
open Real Set ProbabilityTheory
namespace Selection

theorem race18_density {v : ℝ} (hv : 0 ≤ v) :
    gaussianPDFReal 0 1 (v+1) ≤ gaussianPhi (-v) := by
  have hl : -(v+1) < -v := by linarith
  obtain ⟨w,hw,he⟩ := exists_hasDerivAt_eq_slope gaussianPhi (gaussianPDFReal 0 1)
    hl (continuous_iff_continuousAt.mpr fun x =>
      (gaussianPhi_deriv x).continuousAt).continuousOn (fun x _ => gaussianPhi_deriv x)
  rw [show -v- -(v+1) = 1 by ring,div_one] at he
  have h : gaussianPDFReal 0 1 (v+1) ≤ gaussianPDFReal 0 1 w := by
    rw [barrier18_pdf,barrier18_pdf]
    apply mul_le_mul_of_nonneg_left _ value18_constant.le
    rw [exp_le_exp]
    have ht : 0 ≤ -w := by linarith only [hv,hw.2]
    linarith only [pow_le_pow_left₀ ht (by linarith only [hw.1] : -w ≤ v+1) 2]
  linarith only [h,he,gaussianPhi_pos (-(v+1))]

theorem race18_tail {t : ℝ} (ht : 4 ≤ t) :
    2*exp (-t^2/2) ≤ gaussianPhi (-(t-4)) := by
  refine le_trans ?_ (race18_density (by linarith only [ht] : 0 ≤ t-4))
  rw [barrier18_pdf,barrier18C,←div_eq_inv_mul,le_div_iff₀ (by positivity)]
  have h : 6 ≤ exp (-((t-4+1)^2)/2 - -t^2/2) := by
    linarith only [add_one_le_exp (-((t-4+1)^2)/2 - -t^2/2),ht]
  rw [exp_sub,le_div_iff₀ (exp_pos _)] at h
  linarith only [h,mul_le_mul_of_nonneg_left floor18_normal.1 (exp_pos (-t^2/2)).le]

end Selection
