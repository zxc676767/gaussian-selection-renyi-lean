import MillsConclusion
import NormalLogTail

noncomputable section
open Real
namespace Selection

/-- All four assertions of Lemma 10 for the standard normal distribution. -/
theorem lemma10 :
    (∀ x : ℝ, -1 < deriv gaussianOmega x ∧ deriv gaussianOmega x < 0) ∧
    (∀ x : ℝ, 0 < deriv (deriv gaussianOmega) x) ∧
    StrictConcaveOn ℝ Set.univ (fun x => Real.log (gaussianOmega x)) ∧
    StrictConcaveOn ℝ Set.univ (fun x => Real.log (-Real.log (gaussianPhi x))) :=
  ⟨gaussianOmega_deriv_range, gaussianOmega_second_pos,
   gaussianOmega_log_strictConcave, normalLoss_log_strictConcave⟩

end Selection
