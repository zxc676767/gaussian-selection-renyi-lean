import MillsConclusion

/-! Shift ratios of the reverse Gaussian hazard. -/
noncomputable section
open Real
namespace Selection

def omegaRatio (x t y : ℝ) := gaussianOmega (t+y) / gaussianOmega (t+x)

theorem omegaRatio_pos (x t y : ℝ) : 0 < omegaRatio x t y :=
  div_pos (gaussianOmega_pos _) (gaussianOmega_pos _)

theorem omegaRatio_anti {x y : ℝ} (h : x < y) :
    StrictAnti (fun t => omegaRatio x t y) := by
  have hd (a t : ℝ) : HasDerivAt (fun s => log (gaussianOmega (s+a))) (-millsL (t+a)) t := by
    simpa only [Function.comp_def, mul_one] using
      (gaussianOmega_log_deriv (t+a)).comp t ((hasDerivAt_id' t).add_const a)
  have hh : StrictAnti (fun t => log (gaussianOmega (t+y)) - log (gaussianOmega (t+x))) := by
    apply strictAnti_of_deriv_neg
    intro t
    rw [((hd y t).sub (hd x t)).deriv]
    exact sub_neg.mpr (neg_lt_neg (millsL_strict (by linarith)))
  intro a b hab
  apply (log_lt_log_iff (omegaRatio_pos x b y) (omegaRatio_pos x a y)).mp
  simp only [omegaRatio, log_div (gaussianOmega_pos _).ne' (gaussianOmega_pos _).ne']
  exact hh hab

theorem omegaRatio_base (x t : ℝ) : omegaRatio x t x = 1 :=
  div_self (gaussianOmega_pos _).ne'

theorem omegaRatio_deriv (x t : ℝ) : HasDerivAt (omegaRatio x t) (-millsL (t+x)) x := by
  have h := ((gaussianOmega_deriv (t+x)).comp x ((hasDerivAt_id' x).const_add t)).div_const
    (gaussianOmega (t+x))
  simpa only [omegaRatio, millsL, Function.comp_def, mul_one,
    mul_div_cancel_right₀ _ (gaussianOmega_pos _).ne'] using h

end Selection
