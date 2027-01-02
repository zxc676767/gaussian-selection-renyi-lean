import Run18PivotCertPos
import Run18PivotChoiceResult

/-! Symmetric elimination with a counter. Each successful projection consumes one step and every positive pivot contributes one to the answer. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

variable {B : PivotForm18 n} {v : Fin n → ℝ}

def pivotcert18Run : ℕ → PivotForm18 n → ℕ
  | 0, _ => 0
  | j+1, A =>
    match pivotchoice18Pick A with
    | none => 0
    | some w =>
      let r := pivotcert18Run j (pivotform18Next A w)
      if 0 < A w w then r+1 else r

theorem pivotcert18_run (hb : PivotForm18Sym B)
    (h : n ≤ m + Module.finrank ℝ (LinearMap.ker B)) :
    PivotCert18 B (pivotcert18Run m B) := by
  induction m generalizing B with
  | zero =>
    rw [pivotcert18Run]
    apply pivotcert18_zero
    cases hp : pivotchoice18Pick B with
    | none => exact pivotchoice18_zero hb hp
    | some v =>
      have hv : B v v ≠ 0 := pivotchoice18_some hp
      exact (Nat.lt_irrefl 0 (pivotform18_result hb hv h).1).elim
  | succ k ih =>
    rw [pivotcert18Run]
    cases hp : pivotchoice18Pick B with
    | none => exact pivotcert18_zero (pivotchoice18_zero hb hp)
    | some v =>
      have hv : B v v ≠ 0 := pivotchoice18_some hp
      obtain ⟨_,hk,hs,_⟩ := pivotform18_result hb hv h
      have hc := ih hs hk
      by_cases hpos : 0 < B v v
      · simpa only [hpos,if_true] using pivotcert18_pos hb hpos hc
      simpa only [hpos,if_false] using pivotcert18_neg hb (lt_of_le_of_ne (not_lt.mp hpos) hv) hc

theorem pivotcert18_result (hb : PivotForm18Sym B) :
    PivotCert18 B (pivotcert18Run n B) :=
  pivotcert18_run hb (Nat.le_add_right _ _)

end Selection
