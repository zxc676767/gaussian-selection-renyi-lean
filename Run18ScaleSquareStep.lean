import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic

/-! Compare a function with its tangent at a point of a line segment in either direction. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

variable {p : ℝ → ℝ} {x H M v y z : ℝ}

theorem scalesquare18_step (hp : Differentiable ℝ p) (x v : ℝ) :
    ∃ z : ℝ, |z-x| ≤ |v| ∧ deriv p z * v = p (x+v) - p x := by
  have hd (u : ℝ) :
      HasDerivAt (fun t => p (x+t*v)) (deriv p (x+u*v) * v) u := by
    simpa only [Function.comp_def,one_mul] using (hp (x+u*v)).hasDerivAt.comp u
      (((hasDerivAt_id' u).mul_const v).const_add x)
  obtain ⟨c,hc,he⟩ := exists_hasDerivAt_eq_slope (fun t => p (x+t*v))
    (fun t => deriv p (x+t*v) * v) zero_lt_one
    (fun u _ => (hd u).continuousAt.continuousWithinAt) (fun u _ => hd u)
  refine ⟨x+c*v,?_,by simpa using he⟩
  rw [add_sub_cancel_left,abs_mul,abs_of_pos hc.1]
  exact mul_le_of_le_one_left (abs_nonneg v) hc.2.le

end Selection
