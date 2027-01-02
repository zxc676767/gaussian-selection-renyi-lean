import Run18ScaleLimitWeight
import Run18ScaleLimitLift

/-! Both chain rule expressions approach zero as the compact parameter tends to one from the left. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

open ProbabilityTheory MeasureTheory
variable {a b x t : ℝ}

variable {p q : ℝ → ℝ} {c : ℝ}

def scalelimit18D (p : ℝ → ℝ) (x : ℝ) := deriv p x * (1+x)^2
def scalelimit18DD (p : ℝ → ℝ) (x : ℝ) :=
  deriv (deriv p) x * (1+x)^4 + 2 * (deriv p x * (1+x)^3)

theorem scalelimit18_result (hp : ScaleTail18 p) :
    Tendsto (fun t => scalelimit18D p (orbit11Lift t)) (𝓝[<] (1:ℝ)) (𝓝 0) ∧
    Tendsto (fun t => scalelimit18DD p (orbit11Lift t)) (𝓝[<] (1:ℝ)) (𝓝 0) := by
  obtain ⟨M,_,h⟩ := hp
  have h₁ := scalelimit18_weight (p := deriv p) (b := M) (by decide : 2 ≤ 5)
    (fun x hx => (h x hx).1)
  have h₂ := scalelimit18_weight (p := deriv p) (b := M) (by decide : 3 ≤ 5)
    (fun x hx => (h x hx).1)
  have h₃ := scalelimit18_weight (p := deriv (deriv p)) (b := M) (by decide : 4 ≤ 5)
    (fun x hx => (h x hx).2)
  refine ⟨h₁.comp scalelimit18_top,?_⟩
  have hh := (h₃.add (h₂.const_mul 2)).comp scalelimit18_top
  rw [mul_zero,add_zero] at hh
  exact hh

end Selection
