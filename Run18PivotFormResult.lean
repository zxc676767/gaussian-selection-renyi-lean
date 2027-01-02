import Run18PivotFormRank
import Run18PivotFormSquare

/-! With at least the remaining rank in the counter, any nonzero pivot is safe and one less step suffices afterward. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

variable {B : PivotForm18 n} {v : Fin n → ℝ}

theorem pivotform18_result (hb : PivotForm18Sym B) (hv : B v v ≠ 0)
    (h : n ≤ m + Module.finrank ℝ (LinearMap.ker B)) :
    0 < m ∧ n ≤ (m-1) + Module.finrank ℝ (LinearMap.ker (pivotform18Next B v)) ∧
    PivotForm18Sym (pivotform18Next B v) ∧
    ∀ x, B x x = B v v * (B v x / B v v)^2 + pivotform18Next B v x x := by
  have hr := pivotform18_rank hb hv
  have hle := pivotform18_le (pivotform18Next B v)
  exact ⟨by omega,by omega,pivotform18_sym hb v,pivotform18_split hb hv⟩

end Selection
