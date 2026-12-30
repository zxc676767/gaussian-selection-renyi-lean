import TriadMomentsIBP
import TriadMomentsBase

/-! The score at the origin and the integrals of the two differentiated
kernels. These identities are separate from differentiation under the integral. -/
noncomputable section
open MeasureTheory ProbabilityTheory Real
namespace Selection

theorem triad_score_origin {p : Fin 3 → ℝ} (hp : ∀ i, 0 < p i) :
    gaussianJ p 0 0 = 1/3 := by
  have hs : positiveSupport p = Finset.univ := by
    ext i
    simp [mem_positiveSupport, hp i]
  rw [gaussianJ, ← triad_integral_pdf_Phi_sq]
  apply integral_congr_ae
  filter_upwards with t
  simp only [gaussianK, hs, Pi.zero_apply, sub_zero, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]
  rw [pow_succ (gaussianPhi t) 2, mul_assoc, gaussianPhi_mul_omega, mul_comm]

theorem triad_first_moment :
    (∫ x, 3 * ((gaussianPDFReal 0 1 x)^2 * gaussianPhi x)) = 3 / (4*√π) := by
  rw [integral_mul_left, triad_integral_sq_Phi]
  ring

theorem triad_second_moment :
    (∫ x, 6 * (gaussianPDFReal 0 1 x)^3 -
      3 * (x * (gaussianPDFReal 0 1 x)^2 * gaussianPhi x)) = 9 / (4*π*√3) := by
  have h := triad_mul_phi_integrable triad_x_pdf_sq_integrable
  rw [integral_sub (triad_pdf_cube_integrable.const_mul 6) (h.const_mul 3),
    integral_mul_left, integral_mul_left, triad_integral_x_sq_Phi, triad_integral_cube]
  ring

end Selection
