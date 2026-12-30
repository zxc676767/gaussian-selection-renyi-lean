import StripPhase

/-! The entire Laplace transform and its first moment, written using
the real part of the argument only for the norm estimates. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set
namespace Selection

def stripKernel (z : ℂ) (u : ℝ) : ℂ := Complex.exp (z*u - (u:ℂ)^2/2)

def stripJet (z : ℂ) := ∫ t in Ioi (0:ℝ), stripKernel z t

def stripJetOne (z : ℂ) := ∫ t in Ioi (0:ℝ), (t:ℂ)*stripKernel z t

theorem strip_pdf_exp (x u : ℝ) :
    gaussianPDFReal 0 1 x * Real.exp (x*u-u^2/2) = stripD x u := by
  unfold stripD gaussianPDFReal
  simp only [NNReal.coe_one,mul_one,sub_zero]
  rw [mul_assoc,← Real.exp_add]
  congr 2
  ring

theorem strip_kernel_exp (z : ℂ) (t : ℝ) :
    stripKernel z t = ringTrace (z.im*t) * (Real.exp (z.re*t-t^2/2) : ℂ) := by
  rw [stripKernel,ringTrace,Complex.ofReal_exp,← Complex.exp_add]
  congr 1
  push_cast
  linear_combination -(t:ℂ) * Complex.re_add_im z

theorem strip_scale (z : ℂ) (t : ℝ) :
    (gaussianPDFReal 0 1 z.re : ℂ)*stripKernel z t = stripWave (stripD z.re) z.im 0 t := by
  rw [stripWave,sub_zero,← strip_pdf_exp,Complex.ofReal_mul,strip_kernel_exp]
  ring

theorem strip_jet_scale (z : ℂ) :
    (gaussianPDFReal 0 1 z.re : ℂ)*stripJet z =
      ∫ t in Ioi (0:ℝ), stripWave (stripD z.re) z.im 0 t := by
  rw [stripJet,← integral_mul_left]
  exact setIntegral_congr_fun measurableSet_Ioi fun t _ => strip_scale z t

theorem strip_one_scale (z : ℂ) :
    (gaussianPDFReal 0 1 z.re : ℂ)*stripJetOne z =
      ∫ t in Ioi (0:ℝ), stripWave (fun u => u*stripD z.re u) z.im 0 t := by
  rw [stripJetOne,← integral_mul_left]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t _
  change (gaussianPDFReal 0 1 z.re : ℂ)*(t*stripKernel z t) = stripWave _ _ _ t
  rw [mul_left_comm,strip_scale,stripWave,stripWave,Complex.ofReal_mul]
  ring

theorem strip_jet_bound (z : ℂ) (hz : |z.im| ≤ 5/4) :
    gaussianPhi z.re/5 ≤ gaussianPDFReal 0 1 z.re*‖stripJet z‖ ∧
    gaussianPDFReal 0 1 z.re*‖stripJet z‖ ≤ gaussianPhi z.re ∧
    gaussianPDFReal 0 1 z.re*‖stripJetOne z‖ ≤ millsL z.re*gaussianPhi z.re := by
  have hp := gaussianPDFReal_pos 0 1 z.re one_ne_zero
  have he : ∀ w : ℂ, gaussianPDFReal 0 1 z.re * ‖w‖ = ‖(gaussianPDFReal 0 1 z.re : ℂ)*w‖ := by
    intro w
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp]
  rw [he,he (stripJetOne z),strip_jet_scale,strip_one_scale]
  refine ⟨stripWave_fifth _ hz,?_,?_⟩
  · exact (stripWave_bound (f := stripD z.re) (fun _ _ => (stripD_pos _ _).le) _ _).trans_eq
      (strip_mass z.re).2
  · exact (stripWave_bound (f := fun u => u*stripD z.re u)
      (fun _ h => mul_nonneg (le_of_lt h) (stripD_pos _ _).le) _ _).trans_eq (strip_first z.re).2

theorem strip_jet_ne (z : ℂ) (hz : |z.im| ≤ 5/4) : stripJet z ≠ 0 := by
  intro he
  have h := (strip_jet_bound z hz).1
  rw [he,norm_zero,mul_zero] at h
  linarith [gaussianPhi_pos z.re]

end Selection
