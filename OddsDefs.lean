import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! The binary comparison test, notation of Lemma 8 in PowerBounds. -/
noncomputable section
open Filter Real
open scoped Topology
namespace BinaryTest

def regular (A : ℝ → ℝ) : Prop :=
  ∀ t : ℝ, 0 < t → DifferentiableAt ℝ A t ∧ 0 < t * deriv A t ∧ t * deriv A t < A t

def odds (A : ℝ → ℝ) (s : ℝ) : ℝ :=
  log (exp s * deriv A (exp s) / (A (exp s) - exp s * deriv A (exp s)))

def exponent (A : ℝ → ℝ) : ℝ := log 2 / log (A 1)

def gap (A : ℝ → ℝ) (p s : ℝ) : ℝ :=
  log (A (exp s)) - log (1 + exp (p*s)) / p

end BinaryTest
