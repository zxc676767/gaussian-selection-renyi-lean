import MaxIntegrable

/-! An integrable error for introducing an inactive Gaussian coordinate.
Only one-coordinate exponential moments are used. -/
noncomputable section
open Real MeasureTheory ProbabilityTheory
namespace Selection

def seed18Error (v : ℝ) (x : Fin 3 → ℝ) :=
  (exp (2*v * x 2) + exp (-2*v * x 1))/v

theorem seed18_error_integrable (v : ℝ) :
    Integrable (seed18Error v) (gaussianSpace 3) := by
  have he (a : ℝ) (i : Fin 3) :
      Integrable (fun x : Fin 3 → ℝ => exp (a * x i)) (gaussianSpace 3) := by
    by_contra hn
    exact (exp_pos _).ne' ((mgf_gaussianReal (canonical_map 3 i) a).symm.trans (mgf_undef hn))
  exact ((he (2*v) 2).add (he (-2*v) 1)).div_const _

theorem seed18_error_nonneg {v : ℝ} (hv : 0 < v) (x : Fin 3 → ℝ) :
    0 ≤ seed18Error v x := by unfold seed18Error; positivity

theorem seed18_error_point {v t u : ℝ} (hv : 0 < v) (hu : v*t = u)
    (x : Fin 3 → ℝ) :
    x 2 - x 1 - t ≤ exp (-u)*seed18Error v x := by
  have h : exp (v*(x 2 - x 1)) ≤ exp (2*v * x 2) + exp (-2*v * x 1) := by
    rcases le_total (-x 1) (x 2) with hl|hl
    · exact le_add_of_le_of_nonneg (exp_le_exp.mpr (by nlinarith)) (exp_pos _).le
    exact le_add_of_nonneg_of_le (exp_pos _).le (exp_le_exp.mpr (by nlinarith))
  rw [seed18Error,←mul_div_assoc,le_div_iff₀ hv]
  calc
    _ ≤ exp (v*(x 2 - x 1 - t)) := by
      linarith only [add_one_le_exp (v*(x 2 - x 1 - t))]
    _ = exp (-u) * exp (v*(x 2 - x 1)) := by rw [←exp_add,←hu]; congr 1; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h (exp_pos _).le

end Selection
