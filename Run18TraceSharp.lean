import Run18TraceLow
import Run18TraceShannon

/-! The sharp binary Shannon formula for equality and for a budget. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection


theorem trace18_sharp {n : ℕ} [NeZero n] {D h : ℝ}
    (hn : 1 < n) (hd : 0 < D) (hh : h ∈ Ioo 0 (log 2)) :
    ∃! u, u ∈ Ioo (0:ℝ) (1/2) ∧ bin18H u = h ∧
      IsGreatest (bridge18Values D {p : Fin n → ℝ | Law p ∧ mix18H p = h}) (D*bin18G u) ∧
      IsGreatest (bridge18Values D {p : Fin n → ℝ | Law p ∧ mix18H p ≤ h}) (D*bin18G u) := by
  rw [← trace18_level] at hh
  simpa only [trace18_H,trace18_B] using trace18_low hn hd trace18_shannon hh

end Selection
