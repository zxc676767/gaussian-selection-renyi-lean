import Run18ScaleJetBase

/-! First and second product rules at every radius. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

variable {f g : ℝ → ℝ → ℝ} {A B : ℝ}

theorem scalejet18_first (hf : ScaleJet18 f A) (hg : ScaleJet18 g B) (t : ℝ) :
    deriv (fun d => f t d * g t d) =
      fun d => deriv (f t) d * g t d + f t d * deriv (g t) d := by
  funext d
  exact ((hf.diff t d).hasDerivAt.mul (hg.diff t d).hasDerivAt).deriv

theorem scalejet18_second (hf : ScaleJet18 f A) (hg : ScaleJet18 g B) (t d : ℝ) :
    HasDerivAt (deriv (fun u => f t u * g t u))
      (deriv (deriv (f t)) d * g t d + deriv (f t) d * deriv (g t) d +
        (deriv (f t) d * deriv (g t) d + f t d * deriv (deriv (g t)) d)) d := by
  rw [scalejet18_first hf hg]
  exact (((hf.twice t d).hasDerivAt.mul (hg.diff t d).hasDerivAt).add
    ((hf.diff t d).hasDerivAt.mul (hg.twice t d).hasDerivAt))

end Selection
