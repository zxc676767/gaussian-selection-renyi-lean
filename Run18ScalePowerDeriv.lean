import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic

/-! Factor the first two derivatives of a real power so the only denominator is first order in the probability. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

variable {p : ℝ → ℝ} {x a b C D : ℝ}

theorem scalepower18_first (hp : Differentiable ℝ p) (hn : ∀ t, 0 < p t) (α : ℝ) :
    deriv (fun t => p t ^ α) = fun t => deriv p t * α * p t ^ (α-1) := by
  funext t
  exact ((hp t).hasDerivAt.rpow_const (.inl (hn t).ne')).deriv

theorem scalepower18_second (hp : Differentiable ℝ p) (hd : Differentiable ℝ (deriv p))
    (hn : ∀ t, 0 < p t) (α x : ℝ) :
    deriv (deriv (fun t => p t ^ α)) x =
      (deriv (deriv p) x + (α-1) * (deriv p x ^ 2 / p x)) * α * p x ^ (α-1) := by
  rw [scalepower18_first hp hn]
  have h := ((hd x).hasDerivAt.mul_const α).mul
    ((hp x).hasDerivAt.rpow_const (p := α-1) (.inl (hn x).ne'))
  rw [h.deriv,Real.rpow_sub_one (hn x).ne' (α-1)]
  ring

end Selection
