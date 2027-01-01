import Tri8Closed

/-! Differential and integral forms of the canonical three-label
probabilities. No unbounded integral is needed to state the remaining
two-variable or edge tests. -/
noncomputable section
open Real Set ProbabilityTheory MeasureTheory Filter
namespace Selection

def tri8E (a b t : ℝ) :=
  gaussianPDFReal 0 1 t * gaussianPDFReal 0 1 (t+a) * gaussianPhi (t+b)

theorem tri8_E_bound (a b t : ℝ) :
    |tri8E a b t| ≤ scoreNormalConst * gaussianPDFReal 0 1 t := by
  have h0 := gaussianPDFReal_nonneg 0 1 t
  have h1 := gaussianPDFReal_nonneg 0 1 (t+a)
  unfold tri8E
  rw [abs_of_nonneg (mul_nonneg (mul_nonneg h0 h1) (gaussianPhi_pos _).le)]
  have he := mul_le_mul (scoreNormal_le (t+a)) (gaussianPhi_le_one (t+b))
    (gaussianPhi_pos _).le scoreNormalConst_pos.le
  rw [mul_assoc,mul_comm scoreNormalConst]
  exact mul_le_mul_of_nonneg_left (by simpa only [mul_one] using he) h0

theorem tri8_ray_point (a b z t : ℝ) :
    HasDerivAt (fun u => gaussianPDFReal 0 1 t * gaussianPhi (t+a*u)*gaussianPhi (t+b*u))
      (a*tri8E (a*z) (b*z) t + b*tri8E (b*z) (a*z) t) z := by
  have hd (d : ℝ) : HasDerivAt (fun u => gaussianPhi (t+d*u)) (gaussianPDFReal 0 1 (t+d*z)*d) z := by
    simpa only [Function.comp_def,mul_one] using
      (gaussianPhi_deriv (t+d*z)).comp z (((hasDerivAt_id' z).const_mul d).const_add t)
  convert ((hd a).const_mul (gaussianPDFReal 0 1 t)).mul (hd b) using 1
  unfold tri8E
  ring

theorem tri8_ray_deriv (a b z : ℝ) :
    HasDerivAt (fun u => tri8Mass (a*u) (b*u))
      (a*tri8Weight (a*z) (b*z)+b*tri8Weight (b*z) (a*z)) z := by
  have hi (u : ℝ) := tri8_phi_mul (tri8_phi_mul (integrable_gaussianPDFReal 0 1) (a*u)) (b*u)
  have ha : Integrable (fun t => a*tri8E (a*z) (b*z) t) :=
    (tri8_edge_integrable (a*z) (b*z)).const_mul a
  have hb : Integrable (fun t => b*tri8E (b*z) (a*z) t) :=
    (tri8_edge_integrable (b*z) (a*z)).const_mul b
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun u t => gaussianPDFReal 0 1 t*gaussianPhi (t+a*u)*gaussianPhi (t+b*u))
    (F' := fun u t => a*tri8E (a*u) (b*u) t+b*tri8E (b*u) (a*u) t)
    (bound := fun t => ((|a|+|b|)*scoreNormalConst)*gaussianPDFReal 0 1 t)
    (x₀ := z) (μ := volume) (ε := 1) zero_lt_one
    (Eventually.of_forall fun u => (hi u).aestronglyMeasurable)
    (hi z) (ha.add'' hb).aestronglyMeasurable
    (ae_of_all _ fun t u _ => by
      rw [Real.norm_eq_abs]
      refine le_trans (abs_add _ _) ?_
      rw [abs_mul,abs_mul]
      exact (add_le_add
        (mul_le_mul_of_nonneg_left (tri8_E_bound (a*u) (b*u) t) (abs_nonneg a))
        (mul_le_mul_of_nonneg_left (tri8_E_bound (b*u) (a*u) t) (abs_nonneg b))).trans_eq
          (by dsimp only; ring))
    ((integrable_gaussianPDFReal 0 1).const_mul _)
    (ae_of_all _ fun t u _ => tri8_ray_point a b u t)
  have hd := h.2
  rw [integral_add ha hb,integral_mul_left,integral_mul_left] at hd
  unfold tri8E at hd
  rw [tri8_edge_eval,tri8_edge_eval] at hd
  exact hd

theorem tri8_weight_cont (a b : ℝ) : Continuous (fun u => tri8Weight (a*u) (b*u)) := by
  have h : Continuous gaussianPhi :=
    continuous_iff_continuousAt.mpr fun t => (gaussianPhi_deriv t).continuousAt
  unfold tri8Weight
  fun_prop

def tri8Prob (a b : ℝ) := 1/3 +
  ∫ u in (0:ℝ)..1, a*tri8Weight (a*u) (b*u)+b*tri8Weight (b*u) (a*u)

theorem tri8_mass_eval (a b : ℝ) : tri8Mass a b = tri8Prob a b := by
  have h0 : tri8Mass 0 0 = 1/3 := by
    simpa only [tri8Mass,add_zero,sq,mul_assoc] using triad_integral_pdf_Phi_sq
  have hc : Continuous (fun u => a*tri8Weight (a*u) (b*u)+b*tri8Weight (b*u) (a*u)) :=
    (continuous_const.mul (tri8_weight_cont a b)).add (continuous_const.mul (tri8_weight_cont b a))
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun u _ => tri8_ray_deriv a b u) (hc.intervalIntegrable 0 1)
  simp only [mul_one,mul_zero,h0] at he
  unfold tri8Prob
  rw [he]
  ring

end Selection

