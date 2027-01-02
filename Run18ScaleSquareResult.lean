import Run18ScaleSquareLocal
import Run18ScaleEvalTransfer

/-! The squared slope divided by the probability has the same sixth-order decay, expressed without division by the probability. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

variable {p : ℝ → ℝ} {x H M v y z : ℝ}

theorem scalesquare18_result (hp : Differentiable ℝ p) (hd : Differentiable ℝ (deriv p))
    (hn : ∀ t, 0 ≤ p t) (hr : ScaleRate18 p) :
    ∃ D : ℝ, 0 < D ∧ ∀ x : ℝ, 2 ≤ x → x^6 * deriv p x ^ 2 ≤ D * p x := by
  obtain ⟨C,hC,h⟩ := hr
  refine ⟨4 * (64*C+1), by positivity,?_⟩
  intro x hx
  have hx' : 0 < x := by linarith
  let M := (64*C+1) / x^6
  have hv : |deriv p x| ≤ M := by
    unfold M
    rw [le_div_iff₀ (by positivity : 0 < x^6),mul_comm]
    linarith [(h x).1]
  have hb : ∀ t, |t-x| ≤ 1 → |deriv (deriv p) t| ≤ M := by
    intro t ht
    have hu := (abs_le.mp ht).1
    have hl : x^6 ≤ (2*t)^6 := pow_le_pow_left₀ hx'.le (by linarith) _
    have he := mul_le_mul_of_nonneg_right hl (abs_nonneg (deriv (deriv p) t))
    unfold M
    rw [le_div_iff₀ (by positivity : 0 < x^6),mul_comm]
    linarith [(h t).2]
  have hM : 0 < M := by unfold M; positivity
  refine (mul_le_mul_of_nonneg_left (scalesquare18_local hp hd hn hM hv hb)
    (by positivity : 0 ≤ x^6)).trans ?_
  apply le_of_eq
  unfold M
  field_simp

end Selection
