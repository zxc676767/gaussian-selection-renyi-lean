import MillsConclusion

/-! Exponential estimates for opposite shifts of the distribution
function and the reverse hazard of a standard Gaussian. -/
noncomputable section
open Real
namespace Selection

theorem gaussianPhi_shift (x u : ℝ) (hu : 0 ≤ u) :
    gaussianPhi (x-u) ≤ Real.exp (u*x) * gaussianPhi x := by
  have h : StrictMono (fun t : ℝ => log (gaussianPhi t) + t^2/2) := by
    apply strictMono_of_deriv_pos
    intro t
    have hd : HasDerivAt (fun s => log (gaussianPhi s)) (gaussianOmega t) t :=
      (gaussianPhi_deriv t).log (gaussianPhi_pos t).ne'
    rw [(hd.add (((hasDerivAt_id' t).pow 2).div_const 2)).deriv]
    have hp := millsL_pos t
    unfold millsL at hp
    norm_num
    linarith
  rw [← log_le_log_iff (gaussianPhi_pos _) (mul_pos (exp_pos _) (gaussianPhi_pos _)),
    log_mul (exp_pos _).ne' (gaussianPhi_pos _).ne', log_exp]
  linarith [h.monotone (sub_le_self x hu),sq_nonneg u]

theorem gaussianOmega_shift (x u : ℝ) (hu : 0 ≤ u) :
    gaussianOmega (x+u) ≤ Real.exp (-u*x) * gaussianOmega x := by
  have h : StrictAnti (fun t : ℝ => log (gaussianOmega t) + t^2/2) := by
    apply strictAnti_of_deriv_neg
    intro t
    rw [((gaussianOmega_log_deriv t).add (((hasDerivAt_id' t).pow 2).div_const 2)).deriv]
    unfold millsL
    norm_num
    linarith [gaussianOmega_pos t]
  rw [← log_le_log_iff (gaussianOmega_pos _) (mul_pos (exp_pos _) (gaussianOmega_pos _)),
    log_mul (exp_pos _).ne' (gaussianOmega_pos _).ne', log_exp]
  linarith [h.antitone (show x ≤ x + u from le_add_of_nonneg_right hu),sq_nonneg u]

end Selection
