import TiltIntegral
import TiltRatio

noncomputable section
open Real MeasureTheory ProbabilityTheory Set
namespace Selection

theorem tilt_phi_parabola (y u : ℝ) :
    log (gaussianPhi y) + gaussianOmega y*u - u^2/2 ≤ log (gaussianPhi (u+y)) := by
  let F := fun t => log (gaussianPhi t) + t^2/2
  have hd (t : ℝ) : HasDerivAt F (millsL t) t := by
    convert ((gaussianPhi_deriv t).log (gaussianPhi_pos t).ne').add
      (((hasDerivAt_id' t).pow 2).div_const 2) using 1
    unfold millsL gaussianOmega
    ring
  rcases lt_trichotomy y (u+y) with e|e|e
  · obtain ⟨z,hz,he⟩ := exists_hasDerivAt_eq_slope F millsL e
      (fun t _ => (hd t).continuousAt.continuousWithinAt) (fun t _ => hd t)
    have h := (le_div_iff₀ (sub_pos.mpr e)).mp ((millsL_strict hz.1).le.trans_eq he)
    unfold F millsL at h
    linarith
  · rw [show u = 0 by linarith]
    simp
  obtain ⟨z,hz,he⟩ := exists_hasDerivAt_eq_slope F millsL e
    (fun t _ => (hd t).continuousAt.continuousWithinAt) (fun t _ => hd t)
  have h := (div_le_iff₀ (sub_pos.mpr e)).mp (he.symm.trans_le (millsL_strict hz.2).le)
  unfold F millsL at h
  linarith

theorem tilt_floor_kernel {m x r : ℝ} (hr : 0 < r)
    (he : r * gaussianOmega (m-x) = m) (u : ℝ) :
    scoreNormalConst * exp (-(m^2)/2-r*normalLoss (m-x)) *
      exp (-((1+r)/2)*u^2) ≤ tiltD (tiltR r) x (u+(m-x)) := by
  have hw : gaussianPDFReal 0 1 (u+m) ≤ gaussianOmega (u+m) := by
    rw [← gaussianPhi_mul_omega]
    exact mul_le_of_le_one_left (gaussianOmega_pos _).le (gaussianPhi_le_one _)
  rw [tiltD,show u+(m-x)+x=u+m by ring]
  apply le_trans _ (mul_le_mul_of_nonneg_left hw (tiltR_pos _ _).le)
  rw [tiltR,scoreNormal_identity, mul_left_comm (exp _),mul_assoc,← exp_add,← exp_add]
  apply mul_le_mul_of_nonneg_left _ scoreNormalConst_pos.le
  rw [exp_le_exp]
  unfold normalLoss
  linarith only [mul_le_mul_of_nonneg_left (tilt_phi_parabola (m-x) u) hr.le,
    congrArg (· * u) he]

theorem tilt_floor {m x r : ℝ} (hr : 1 ≤ r) (hx : 0 ≤ x)
    (he : r * gaussianOmega (m-x) = m) :
    exp (-(m^2)/2-r*normalLoss (m-x))/√(1+r) ≤ ∫ t, tiltD (tiltR r) x t := by
  have hp : 0 < r := by linarith
  have hi := ((tiltD_int (tiltR_cont r) (tiltR_pos r) (tiltR_bound hr) hx).comp_add_right (m-x))
  have hu := integral_mono ((integrable_exp_neg_mul_sq
    (by positivity : 0 < (1+r)/2)).const_mul _) hi (tilt_floor_kernel hp he)
  rw [integral_mul_left,integral_gaussian, integral_add_right_eq_self,
    show π/((1+r)/2) = (2*π)/(1+r) by rw [div_div_eq_mul_div,mul_comm π], sqrt_div (by positivity)] at hu
  apply le_trans _ hu
  unfold scoreNormalConst
  exact le_of_eq (by field_simp)

end Selection
