import TriadMoments
import MillsBase

/-! Integration by parts for the remaining scalar Gaussian moments. -/
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology
namespace Selection

theorem triad_pdf_sq_deriv (x : ℝ) :
    HasDerivAt (fun t => (gaussianPDFReal 0 1 t)^2)
      ((-2) * (x * (gaussianPDFReal 0 1 x)^2)) x := by
  convert (standardPDF_deriv x).pow 2 using 1
  norm_num
  ring

theorem triad_x_pdf_sq_integrable :
    Integrable (fun x => x * (gaussianPDFReal 0 1 x)^2) := by
  have hi := (integrable_mul_exp_neg_mul_sq (by norm_num : (0:ℝ) < 1)).const_mul
    ((√(2*π))⁻¹ ^ 2)
  simp only [triad_pdf_sq]
  exact hi.congr (ae_of_all _ fun x => mul_left_comm _ _ _)

theorem triad_integral_x_sq_Phi :
    (∫ x, x * (gaussianPDFReal 0 1 x)^2 * gaussianPhi x) =
      (1/2 : ℝ) * (∫ x, (gaussianPDFReal 0 1 x)^3) := by
  have h := integral_mul_deriv_eq_deriv_mul_of_integrable
    (u := fun x => (gaussianPDFReal 0 1 x)^2) (v := gaussianPhi)
    (u' := fun x => (-2) * (x * (gaussianPDFReal 0 1 x)^2))
    (v' := gaussianPDFReal 0 1) triad_pdf_sq_deriv gaussianPhi_deriv
    (by
      change Integrable (fun x => (gaussianPDFReal 0 1 x)^2 * gaussianPDFReal 0 1 x)
      simp only [← pow_succ]
      exact triad_pdf_cube_integrable)
    (triad_mul_phi_integrable (triad_x_pdf_sq_integrable.const_mul (-2)))
    (triad_mul_phi_integrable triad_pdf_sq_integrable)
  simp only [← pow_succ, mul_assoc (-2 : ℝ), show (2+1:ℕ) = 3 from rfl] at h
  rw [integral_mul_left] at h
  linarith

end Selection
