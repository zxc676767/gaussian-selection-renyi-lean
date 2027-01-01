import Run18TurnSmooth
import Run18TurnSandwich

/-! Finite Sudakov–Fernique comparison with common offsets.
No invertibility assumption on the covariance matrices. -/
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology
namespace Selection


theorem turn18_max {n m r : ℕ} [NeZero n]
    {A : Fin n → Fin m → ℝ} {B : Fin n → Fin r → ℝ}
    (hd : ∀ i j, gibbs18Inc A i j ≤ gibbs18Inc B i j)
    (d : Fin n → ℝ) : turn18Value A d ≤ turn18Value B d := by
  by_contra! h
  let k := (|log n| + 1) / (turn18Value A d - turn18Value B d)
  have hp := sub_pos.mpr h
  have hk : 0 < k := by unfold k; positivity
  have he : k*(turn18Value A d-turn18Value B d) = |log n| + 1 := div_mul_cancel₀ _ hp.ne'
  have hu (i j) : gibbs18Inc (turn18Scale k A) i j ≤ gibbs18Inc (turn18Scale k B) i j := by
    rw [turn18_scale, turn18_scale]
    exact mul_le_mul_of_nonneg_left (hd i j) (sq_nonneg k)
  have hv : turn18Smooth (turn18Scale k A) (fun i => k*d i) ≤
      turn18Smooth (turn18Scale k B) (fun i => k*d i) := turn18_smooth hu _
  linarith only [he, (turn18_sandwich hk.le A d).1, (turn18_sandwich hk.le B d).2,
    hv, le_abs_self (log n)]

end Selection
