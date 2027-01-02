import Run18ScaleEvalResult
import Upper17Analytic

/-! A Gaussian product averaged over the common score is analytic, positive and at most one. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

open ProbabilityTheory MeasureTheory
variable {a b x t : ℝ}

variable {p q : ℝ → ℝ} {c : ℝ}

def scalemix18P (k l m : ℕ) (a b c d : ℝ) :=
  upper17Eval (pg9_normal 0) (upper17Mix k l m (a*d) (b*d) (c*d))

theorem scalemix18_analytic (k l m : ℕ) (a b c d : ℝ) :
    AnalyticAt ℝ (scalemix18P k l m a b c) d := by
  have ht : AnalyticAt ℝ (fun y => upper17Mix k l m (a*y) (b*y) (c*y)) d :=
    upper17_mix_analytic k l m (analyticAt_const.mul analyticAt_id)
      (analyticAt_const.mul analyticAt_id) (analyticAt_const.mul analyticAt_id)
  exact ((upper17Eval (pg9_normal 0)).analyticAt _).comp ht

theorem scalemix18_pos (k l m : ℕ) (a b c d : ℝ) :
    0 < scalemix18P k l m a b c d := by
  rw [scalemix18P,upper17_eval]
  simp only [pow_zero,mul_one]
  have hf (t : ℝ) : 0 < (upper17Mix k l m (a*d) (b*d) (c*d) t).re := by
    rw [upper17_mix_apply]
    exact mul_pos (mul_pos (pow_pos (gaussianPhi_pos _) _) (pow_pos (gaussianPhi_pos _) _))
      (pow_pos (gaussianPhi_pos _) _)
  exact upper17_eval_pos _ hf

theorem scalemix18_le (k l m : ℕ) (a b c d : ℝ) :
    scalemix18P k l m a b c d ≤ 1 := by
  obtain ⟨_,hM⟩ := scaleshift18_result k l m a b c
  rw [scalemix18P,upper17_eval]
  apply le_trans _ (integral_gaussianPDFReal_eq_one 0 one_ne_zero).le
  apply integral_mono (upper17_integrable (pg9_normal 0) _) (integrable_gaussianPDFReal 0 1)
  intro t
  simp only [pow_zero,mul_one]
  exact mul_le_of_le_one_right (gaussianPDFReal_pos _ _ _ (by simp)).le
    ((le_abs_self _).trans (hM.unit t d))

end Selection
