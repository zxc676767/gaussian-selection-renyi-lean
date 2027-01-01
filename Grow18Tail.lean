import MaxIntegrable

/-! An integrable error for introducing an inactive Gaussian coordinate.
Only one-coordinate exponential moments are used. -/
noncomputable section
open Real MeasureTheory ProbabilityTheory
namespace Selection

variable {n : ℕ} (j k : Fin n)

def grow18Error (v : ℝ) (x : Fin n → ℝ) :=
  (exp (2*v * x k) + exp (-2*v * x j))/v

theorem grow18_error_integrable (v : ℝ) :
    Integrable (grow18Error j k v) (gaussianSpace n) := by
  have he (a : ℝ) (i : Fin n) :
      Integrable (fun x : Fin n → ℝ => exp (a * x i)) (gaussianSpace n) := by
    by_contra hn
    exact (exp_pos _).ne' ((mgf_gaussianReal (canonical_map n i) a).symm.trans (mgf_undef hn))
  exact ((he (2*v) k).add (he (-2*v) j)).div_const _

theorem grow18_error_nonneg {v : ℝ} (hv : 0 < v) (x : Fin n → ℝ) :
    0 ≤ grow18Error j k v x := by unfold grow18Error; positivity

theorem grow18_error_point {v t u : ℝ} (hv : 0 < v) (hu : v*t = u)
    (x : Fin n → ℝ) :
    x k - x j - t ≤ exp (-u)*grow18Error j k v x := by
  have h : exp (v*(x k - x j)) ≤ exp (2*v * x k) + exp (-2*v * x j) := by
    rcases le_total (-x j) (x k) with hl|hl
    · exact le_add_of_le_of_nonneg (exp_le_exp.mpr (by nlinarith)) (exp_pos _).le
    exact le_add_of_nonneg_of_le (exp_pos _).le (exp_le_exp.mpr (by nlinarith))
  rw [grow18Error,←mul_div_assoc,le_div_iff₀ hv]
  calc
    _ ≤ exp (v*(x k - x j - t)) := by
      linarith only [add_one_le_exp (v*(x k - x j - t))]
    _ = exp (-u) * exp (v*(x k - x j)) := by rw [←exp_add,←hu]; congr 1; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h (exp_pos _).le

end Selection
