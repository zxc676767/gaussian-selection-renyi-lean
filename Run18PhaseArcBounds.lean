import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Tactic

/-! The principal angle in units of pi lies strictly between minus and plus one half. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

variable {F g : ℝ → ℝ} {a b c x : ℝ}

def phasearc18Theta (F : ℝ → ℝ) (x : ℝ) :=
  Real.arctan (deriv F x / F x) / π

def phasearc18R (F : ℝ → ℝ) (x : ℝ) :=
  ((deriv F x)^2 - F x * deriv (deriv F) x) /
    (π * ((F x)^2 + (deriv F x)^2))

def phasearc18Rem (a : ℝ) (q : ℝ → ℝ) (x : ℝ) :=
  -Real.arctan ((x-a)*q x) / π

theorem phasearc18_bounds (F : ℝ → ℝ) (x : ℝ) :
    -(1/2 : ℝ) < phasearc18Theta F x ∧ phasearc18Theta F x < 1/2 := by
  rw [phasearc18Theta,lt_div_iff₀ Real.pi_pos,div_lt_iff₀ Real.pi_pos]
  constructor
  · linarith [Real.neg_pi_div_two_lt_arctan (deriv F x / F x)]
  linarith [Real.arctan_lt_pi_div_two (deriv F x / F x)]

theorem phasearc18_zero (a : ℝ) (q : ℝ → ℝ) : phasearc18Rem a q a = 0 := by
  simp [phasearc18Rem]

end Selection
