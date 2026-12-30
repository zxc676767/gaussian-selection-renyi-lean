import ThresholdBinary

noncomputable section
open Real Selection ProbabilityTheory MeasureTheory
namespace SharpGap

theorem pair_cross_eq (d : ℝ) :
    (∫ t, gaussianPDFReal 0 1 t * gaussianPDFReal 0 1 (t+d)) =
    gaussianPDFReal 0 1 (d/√2) / √2 := by
  have he : (fun t => gaussianPDFReal 0 1 t * gaussianPDFReal 0 1 (t+d)) =
      fun t => exp (-(d^2)/4) * (gaussianPDFReal 0 1 (t+d/2))^2 := by
    funext t
    simp only [pdf_eq,wo, mul_pow]
    rw [mul_mul_mul_comm, ← exp_add, mul_left_comm (exp (-(d^2)/4)) (ga^2), sq (exp _), ← exp_add, ← exp_add]
    ring_nf
  rw [he, integral_mul_left, integral_add_right_eq_self (fun t => (gaussianPDFReal 0 1 t)^2),
    triad_integral_sq, pdf_eq, wo, div_pow, sq_sqrt (by norm_num),
    show - (d^2/2)/2 = -(d^2)/4 by ring, ga, Real.sqrt_mul (by norm_num)]
  have hpi := pi_pos
  field_simp
  linarith [congrArg (fun x => x*√π) (sq_sqrt (by norm_num : (0:ℝ) ≤ 2))]

theorem pairWin_eq (d : ℝ) : pairWin d = gaussianPhi (d/√2) := by
  let f := fun t => pairWin t - gaussianPhi (t/√2)
  have hd (x : ℝ) : HasDerivAt f 0 x := by
    have hp := pair_cross_d x
    rw [pair_cross_eq] at hp
    convert hp.sub ((gaussianPhi_deriv _).comp x ((hasDerivAt_id' x).div_const (√2))) using 1
    ring
  have hh := monotone_of_deriv_nonneg (fun x => (hd x).differentiableAt)
    (fun x => (hd x).deriv.ge)
  have hu := antitone_of_deriv_nonpos (fun x => (hd x).differentiableAt)
    (fun x => (hd x).deriv.le)
  have hf : f 0 = 0 := by
    have h := triad_phi_add_neg 0
    rw [neg_zero] at h
    dsimp [f]
    rw [zero_div, pairWin_zero]
    linarith
  apply sub_eq_zero.mp
  rcases le_total 0 d with h|h
  · exact (le_antisymm (hu h) (hh h)).trans hf
  exact (le_antisymm (hh h) (hu h)).trans hf

end SharpGap
