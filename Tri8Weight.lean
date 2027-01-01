import Tri8Normal

/-! Closed Gaussian evaluations for the triangular edge weights.
A common convolution and a cubic Gaussian identity remove the two
density integrals from each tie derivative. -/
noncomputable section
open Real Set ProbabilityTheory MeasureTheory Filter
namespace Selection

def tri8Center (b : ℝ) := ∫ t, (gaussianPDFReal 0 1 t)^2 * gaussianPhi (t+b)
def tri8Weight (a b : ℝ) :=
  exp (-(a^2)/4) * (gaussianPhi ((2*b-a)/√6)/(2*√π))

theorem tri8_phi_mul {f : ℝ → ℝ} (hf : Integrable f) (b : ℝ) :
    Integrable (fun t => f t * gaussianPhi (t+b)) := by
  have hc : Continuous (fun t => gaussianPhi (t+b)) := by
    have h : Continuous gaussianPhi :=
      continuous_iff_continuousAt.mpr fun t => (gaussianPhi_deriv t).continuousAt
    exact h.comp (continuous_id.add continuous_const)
  have h := hf.bdd_mul hc.aestronglyMeasurable ⟨1,fun t => by
    rw [Real.norm_eq_abs,abs_of_pos (gaussianPhi_pos _)]
    exact gaussianPhi_le_one _⟩
  simpa only [mul_comm] using h

theorem tri8_edge_integrable (a b : ℝ) :
    Integrable (fun t => gaussianPDFReal 0 1 t*gaussianPDFReal 0 1 (t+a)*gaussianPhi (t+b)) := by
  apply tri8_phi_mul
  have hc : Continuous (fun t => gaussianPDFReal 0 1 (t+a)) := by
    have h : Continuous (gaussianPDFReal 0 1) :=
      continuous_iff_continuousAt.mpr fun t => (standardPDF_deriv t).continuousAt
    exact h.comp (continuous_id.add continuous_const)
  have h := (integrable_gaussianPDFReal 0 1).bdd_mul hc.aestronglyMeasurable
    ⟨scoreNormalConst,fun t => by
      rw [Real.norm_eq_abs,abs_of_nonneg (gaussianPDFReal_nonneg _ _ _)]
      exact scoreNormal_le _⟩
  simpa only [mul_comm] using h

theorem tri8_cube_shift (b t : ℝ) :
    (gaussianPDFReal 0 1 t)^2*gaussianPDFReal 0 1 (t+b) =
      exp (-(b^2)/3)*(gaussianPDFReal 0 1 (t+b/3))^3 := by
  simp only [scoreNormal_identity,mul_pow]
  rw [← exp_nat_mul,← exp_nat_mul]
  rw [mul_mul_mul_comm,← exp_add,mul_left_comm (exp _),← exp_add]
  norm_num
  ring_nf

theorem tri8_centred_deriv (b : ℝ) :
    HasDerivAt tri8Center (exp (-(b^2)/3)*(1/(2*π*√3))) b := by
  have he (z : ℝ) : Integrable (fun t => (gaussianPDFReal 0 1 t)^2 *
      gaussianPDFReal 0 1 (t+z)) := by
    simp only [tri8_cube_shift]
    exact (triad_pdf_cube_integrable.comp_add_right (z/3)).const_mul _
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun z t => (gaussianPDFReal 0 1 t)^2*gaussianPhi (t+z))
    (F' := fun z t => (gaussianPDFReal 0 1 t)^2*gaussianPDFReal 0 1 (t+z))
    (bound := fun t => (gaussianPDFReal 0 1 t)^2*scoreNormalConst)
    (x₀ := b) (μ := volume) (ε := 1) zero_lt_one
    (Eventually.of_forall fun z => (tri8_phi_mul triad_pdf_sq_integrable z).aestronglyMeasurable)
    (tri8_phi_mul triad_pdf_sq_integrable b) (he b).aestronglyMeasurable
    (ae_of_all _ fun t z _ => by
      rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (sq_nonneg _)
        (gaussianPDFReal_nonneg _ _ _))]
      exact mul_le_mul_of_nonneg_left (scoreNormal_le _) (sq_nonneg _))
    (triad_pdf_sq_integrable.mul_const _)
    (ae_of_all _ fun t z _ => by
      simpa only [Function.comp_def,mul_one] using
        ((gaussianPhi_deriv (t+z)).comp z ((hasDerivAt_id' z).const_add t)).const_mul
          ((gaussianPDFReal 0 1 t)^2))
  have hd := h.2
  simp only [tri8_cube_shift] at hd
  rw [integral_mul_left, integral_add_right_eq_self (fun t => (gaussianPDFReal 0 1 t)^3) (b/3),
    triad_integral_cube] at hd
  exact hd

end Selection
