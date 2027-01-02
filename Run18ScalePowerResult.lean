import Run18ScalePowerDeriv
import Run18ScalePowerBound
import Run18ScaleSquareResult

/-! Positive probability powers inherit the radial decay for every order strictly greater than one. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

variable {p : ℝ → ℝ} {x a b C D : ℝ}

def ScaleTail18 (p : ℝ → ℝ) : Prop :=
  ∃ M : ℝ, 0 ≤ M ∧ ∀ x : ℝ, 2 ≤ x →
    x^6 * |deriv p x| ≤ M ∧ x^6 * |deriv (deriv p) x| ≤ M

theorem scalepower18_result (ha : 1 < α)
    (hp : Differentiable ℝ p) (hd : Differentiable ℝ (deriv p))
    (hn : ∀ t, 0 < p t) (hu : ∀ t, p t ≤ 1) (hr : ScaleRate18 p) :
    ScaleTail18 (fun x => p x ^ α) := by
  obtain ⟨D,hD,h⟩ := scalesquare18_result hp hd (fun t => (hn t).le) hr
  obtain ⟨C,hC,hb⟩ := hr
  have ha' : 0 < α := by linarith
  have he := sub_pos.mpr ha
  refine ⟨(C+(α-1)*D)*α,by positivity,?_⟩
  intro x hx
  rw [scalepower18_second hp hd hn,scalepower18_first hp hn]
  constructor
  · exact (scalepower18_factor ha (hn x) (hu x) (hb x).1).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) ha'.le)
  exact scalepower18_factor ha (hn x) (hu x)
    (scalepower18_add ha (hn x) (hb x).2 (h x hx))

end Selection
