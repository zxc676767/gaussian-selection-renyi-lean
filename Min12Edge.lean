import Tri8Ray

noncomputable section
open Set Real MeasureTheory Filter ProbabilityTheory
open scoped Topology
namespace Selection

theorem min12_edge_point (x y a b z t : ℝ) :
    HasDerivAt (fun u => gaussianPDFReal 0 1 t * gaussianPhi (t+(x+a*u))*gaussianPhi (t+(y+b*u)))
      (a*tri8E (x+a*z) (y+b*z) t + b*tri8E (y+b*z) (x+a*z) t) z := by
  have hd (x d : ℝ) : HasDerivAt (fun u => gaussianPhi (t+(x+d*u)))
      (gaussianPDFReal 0 1 (t+(x+d*z))*d) z := by
    simpa only [Function.comp_def,mul_one] using
      (gaussianPhi_deriv (t+(x+d*z))).comp z
        ((((hasDerivAt_id' z).const_mul d).const_add x).const_add t)
  convert ((hd x a).const_mul (gaussianPDFReal 0 1 t)).mul (hd y b) using 1
  unfold tri8E
  ring

theorem min12_edge_deriv (x y a b z : ℝ) :
    HasDerivAt (fun u => tri8Mass ((x+a*u)) ((y+b*u)))
      (a*tri8Weight ((x+a*z)) ((y+b*z))+b*tri8Weight ((y+b*z)) ((x+a*z))) z := by
  have hi (u : ℝ) := tri8_phi_mul (tri8_phi_mul (integrable_gaussianPDFReal 0 1) ((x+a*u))) ((y+b*u))
  have ha : Integrable (fun t => a*tri8E ((x+a*z)) ((y+b*z)) t) :=
    (tri8_edge_integrable ((x+a*z)) ((y+b*z))).const_mul a
  have hb : Integrable (fun t => b*tri8E ((y+b*z)) ((x+a*z)) t) :=
    (tri8_edge_integrable ((y+b*z)) ((x+a*z))).const_mul b
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun u t => gaussianPDFReal 0 1 t*gaussianPhi (t+(x+a*u))*gaussianPhi (t+(y+b*u)))
    (F' := fun u t => a*tri8E ((x+a*u)) ((y+b*u)) t+b*tri8E ((y+b*u)) ((x+a*u)) t)
    (bound := fun t => ((|a|+|b|)*scoreNormalConst)*gaussianPDFReal 0 1 t)
    (x₀ := z) (μ := volume) (ε := 1) zero_lt_one
    (Eventually.of_forall fun u => (hi u).aestronglyMeasurable)
    (hi z) (ha.add'' hb).aestronglyMeasurable
    (ae_of_all _ fun t u _ => by
      rw [Real.norm_eq_abs]
      refine le_trans (abs_add _ _) ?_
      rw [abs_mul,abs_mul]
      exact (add_le_add
        (mul_le_mul_of_nonneg_left (tri8_E_bound ((x+a*u)) ((y+b*u)) t) (abs_nonneg a))
        (mul_le_mul_of_nonneg_left (tri8_E_bound ((y+b*u)) ((x+a*u)) t) (abs_nonneg b))).trans_eq
          (by dsimp only; ring))
    ((integrable_gaussianPDFReal 0 1).const_mul _)
    (ae_of_all _ fun t u _ => min12_edge_point x y a b u t)
  have hd := h.2
  rw [integral_add ha hb,integral_mul_left,integral_mul_left] at hd
  unfold tri8E at hd
  rw [tri8_edge_eval,tri8_edge_eval] at hd
  exact hd


def min12Edge (a b c : ℝ) := tri8Weight (a-b) (a-c)

theorem min12_edge_pos (a b c : ℝ) : 0 < min12Edge a b c :=
  mul_pos (exp_pos _) (div_pos (gaussianPhi_pos _) (by positivity))

theorem min12_edge_comm (a b c : ℝ) : min12Edge a b c = min12Edge b a c := by
  unfold min12Edge tri8Weight
  rw [show (a-b)^2=(b-a)^2 by ring,show 2*(a-c)-(a-b)=2*(b-c)-(b-a) by ring]

theorem min12_edge_zero (x y a b : ℝ) :
    HasDerivAt (fun u => tri8Mass (x+a*u) (y+b*u))
      (a*tri8Weight x y + b*tri8Weight y x) 0 := by
  simpa only [mul_zero,add_zero] using min12_edge_deriv x y a b 0

end Selection
