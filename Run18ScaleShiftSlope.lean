import Run18ScaleEnvelopeResult
import Run18ScaleJetBase

/-! Differentiate a single shifted Gaussian distribution function twice with respect to the radius. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

open ProbabilityTheory MeasureTheory
variable {a b x t : ℝ}

def scaleshift18F (a t d : ℝ) := gaussianPhi (t+a*d)

theorem scaleshift18_phi (x : ℝ) : |gaussianPhi x| ≤ 1 := by
  rw [abs_of_pos (gaussianPhi_pos x)]
  exact gaussianPhi_le_one _

theorem scaleshift18_first (a t d : ℝ) :
    HasDerivAt (scaleshift18F a t) (gaussianPDFReal 0 1 (t+a*d)*a) d := by
  have h := (gaussianPhi_deriv (t+a*d)).comp d
    (((hasDerivAt_id' d).const_mul a).const_add t)
  simpa only [mul_one] using h

theorem scaleshift18_second (a t d : ℝ) :
    HasDerivAt (deriv (scaleshift18F a t))
      (- (t+a*d) * gaussianPDFReal 0 1 (t+a*d) * a * a) d := by
  have he : deriv (scaleshift18F a t) = fun x => gaussianPDFReal 0 1 (t+a*x)*a :=
    funext (fun x => (scaleshift18_first a t x).deriv)
  rw [he]
  have h := ((standardPDF_deriv (t+a*d)).comp d
    (((hasDerivAt_id' d).const_mul a).const_add t)).mul_const a
  simpa only [mul_one,Function.comp_def] using h

end Selection
