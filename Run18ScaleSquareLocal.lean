import Run18ScaleSquareStep
import Run18ScaleSquareSlope

/-! A local Glaeser-type inequality. The derivative and curvature bounds are needed only within distance one. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

variable {p : ℝ → ℝ} {x H M v y z : ℝ}

theorem scalesquare18_local (hp : Differentiable ℝ p) (hd : Differentiable ℝ (deriv p))
    (hn : ∀ t, 0 ≤ p t) (hm : 0 < M) (hv : |deriv p x| ≤ M)
    (hb : ∀ t, |t-x| ≤ 1 → |deriv (deriv p) t| ≤ M) :
    deriv p x ^ 2 ≤ 4 * M * p x := by
  let v := -deriv p x / (2*M)
  have hv' : |v| = |deriv p x|/(2*M) := by
    rw [show v = -deriv p x / (2*M) from rfl,abs_div,abs_neg,abs_of_pos (by positivity : 0 < 2*M)]
  have hle : |v| ≤ 1 := by
    rw [hv',div_le_iff₀ (by positivity)]
    linarith
  obtain ⟨z,hz,he⟩ := scalesquare18_step hp x v
  have hu : |deriv p z - deriv p x| ≤ |deriv p x| / 2 := by
    refine (scalesquare18_slope hd hb (hz.trans hle)).trans ?_
    refine (mul_le_mul_of_nonneg_left hz hm.le).trans ?_
    rw [hv']
    exact le_of_eq (by field_simp; ring)
  have ht : -(deriv p z * deriv p x) / (2*M) = p (x+v) - p x := by
    rw [← he]
    unfold v
    ring
  rw [div_eq_iff (by positivity)] at ht
  linarith [scalesquare18_pair hu,mul_nonneg hm.le (hn (x+v))]

end Selection
