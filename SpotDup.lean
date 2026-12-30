import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.Tactic.Linarith

/-! At the specified centre the Gamma quotient reduces by duplication. -/
noncomputable section
open Real
namespace Selection

theorem spot_dup {θ a : ℝ} (ht : 0 < θ) (hu : θ < 1) (ha : 0 < a)
    (he : 2*a = 1-2*θ) :
    Real.log ((Real.Gamma (2*a+θ) / Real.Gamma (2*a)) /
      (Real.Gamma (a+θ) / Real.Gamma a)) = 2*θ*Real.log 2 := by
  have hA := Real.Gamma_pos_of_pos ha
  have hB := Real.Gamma_pos_of_pos (show 0 < 2*a+θ by linarith only [he,hu])
  have hC := Real.Gamma_pos_of_pos (mul_pos two_pos ha)
  have hD := Real.Gamma_pos_of_pos (add_pos ha ht)
  have hP := Real.rpow_pos_of_pos (two_pos : (0 : ℝ) < 2) (2*θ)
  have hd := Real.Gamma_mul_Gamma_add_half_of_pos ha
  rw [show a + 1/2 = 2*a+θ by linarith only [he],
    show 1 - 2*a = 2*θ by linarith only [he],← Real.Gamma_one_half_eq,
    show (1:ℝ)/2 = a+θ by linarith only [he]] at hd
  have h := congrArg Real.log hd
  rw [Real.log_mul hA.ne' hB.ne',Real.log_mul (mul_pos hC hP).ne' hD.ne',
    Real.log_mul hC.ne' hP.ne',Real.log_rpow two_pos] at h
  rw [Real.log_div (div_pos hB hC).ne' (div_pos hD hA).ne',
    Real.log_div hB.ne' hC.ne',Real.log_div hD.ne' hA.ne']
  linarith only [h]

end Selection
