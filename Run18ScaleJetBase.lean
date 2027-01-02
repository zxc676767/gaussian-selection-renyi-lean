import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic

/-! Uniform bounds on pointwise factors, with six powers of radius absorbed in the first and second derivatives. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

variable {f g : ℝ → ℝ → ℝ} {A B : ℝ}

structure ScaleJet18 (f : ℝ → ℝ → ℝ) (A : ℝ) : Prop where
  pos : 0 ≤ A
  diff : ∀ t d, DifferentiableAt ℝ (f t) d
  twice : ∀ t d, DifferentiableAt ℝ (deriv (f t)) d
  unit : ∀ t d, |f t d| ≤ 1
  slope : ∀ t d, |deriv (f t) d| ≤ A
  first : ∀ t d, d^6 * |deriv (f t) d| ≤ A * (1+t^6)
  second : ∀ t d, d^6 * |deriv (deriv (f t)) d| ≤ A * (1+t^6)

theorem scalejet18_const (g : ℝ → ℝ) (hg : ∀ t, |g t| ≤ 1) :
    ScaleJet18 (fun t _ => g t) 0 := by
  refine ⟨le_rfl,fun _ _ => differentiableAt_const _,?_,fun t _ => hg t,?_,?_,?_⟩
  · intro t d
    simp only [deriv_const']
    exact differentiableAt_const _
  · simp
  · simp
  simp

end Selection
