import TriadSecond
import TriadMomentsScore
import TriadThreshold

/-! Pointwise test at a three-way tie for the actual Gaussian integral. -/
noncomputable section
open Real MeasureTheory ProbabilityTheory Filter
namespace Selection

theorem triadG_at_zero : triadG 0 =
    fun t => 3 * ((gaussianPDFReal 0 1 t)^2 * gaussianPhi t) := by
  funext t
  simp only [triadG, add_zero, gaussianOmega]
  field_simp [(gaussianPhi_pos t).ne']
  ring

theorem triadD_at_zero : triadD 0 =
    fun t => 6 * (gaussianPDFReal 0 1 t)^3 -
      3 * (t * (gaussianPDFReal 0 1 t)^2 * gaussianPhi t) := by
  funext t
  simp only [triadD, add_zero, gaussianOmega]
  field_simp [(gaussianPhi_pos t).ne']
  ring

theorem triadG_integrable (v : ℝ) : Integrable (triadG v) := by
  rw [← triad_scoreDerivative]
  exact (gaussianJ_integral_deriv triadLaw_prob 0 v).1

theorem triadJ_first :
    HasDerivAt (gaussianJ triadLaw 0) (3 / (4 * √π)) 0 := by
  have h := (gaussianJ_integral_deriv triadLaw_prob 0 0).2
  rw [triad_scoreDerivative, triadG_at_zero, triad_first_moment] at h
  exact h

theorem triadJ_second :
    HasDerivAt (deriv (gaussianJ triadLaw 0)) (9 / (4 * π * √3)) 0 := by
  have he : deriv (gaussianJ triadLaw 0) = fun v => ∫ t, triadG v t := by
    funext v
    rw [(gaussianJ_integral_deriv triadLaw_prob 0 v).2.deriv, triad_scoreDerivative]
  have hm : Integrable (triadD 0) := by
    rw [triadD_at_zero]
    exact (triad_pdf_cube_integrable.const_mul 6).sub
      ((triad_mul_phi_integrable triad_x_pdf_sq_integrable).const_mul 3)
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := triadG) (F' := triadD)
    (bound := fun t => (6 * scoreNormalConst + 6 * exp (1/2)) * scoreMajorant 2 t)
    (x₀ := 0) (μ := volume) (ε := 1) zero_lt_one
    (Eventually.of_forall fun v => (triadG_integrable v).aestronglyMeasurable)
    (triadG_integrable 0) hm.aestronglyMeasurable
    (ae_of_all _ fun t _ hv => triadD_bound t hv)
    ((scoreMajorant_integrable 2).const_mul _)
    (ae_of_all _ fun t v _ => triadG_deriv v t)
  rw [he]
  have h₂ := h.2
  rw [triadD_at_zero, triad_second_moment] at h₂
  exact h₂

theorem triadJ_transition {α : ℝ} (ha : 1 < α) :
    let D := deriv (deriv (fun x => gaussianJ triadLaw 0 x ^ (α-1))) 0
    (D < 0 ↔ α < triadOrder) ∧ (D = 0 ↔ α = triadOrder) ∧ (0 < D ↔ triadOrder < α) :=
  triad_curvature_sign (gaussianJ_pos triadLaw_prob 0)
    (gaussianJ_differentiable triadLaw_prob 0)
    (triad_score_origin (fun _ => by norm_num [triadLaw])) triadJ_first triadJ_second ha

end Selection
