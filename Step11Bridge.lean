import Step11Base
import Sharp10Join

noncomputable section
open Set Real MeasureTheory ProbabilityTheory Filter
open scoped Topology
namespace Selection

/- The isolated integer sums agree with the ones used by the analytic error proofs.
No interpolation or rounding is hidden in the transfer. -/
theorem step11_term_eq (a : Cert8Box) (i : ℕ) (j : Fin 64) :
    sharp10Term a i j = step11Term a i j := by
  rfl

theorem step11_strip_eq (a : Cert8Box) (i n : ℕ) :
    sharp10Strip a i n = step11Strip a i n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [sharp10Strip,step11Strip,ih,step11_term_eq]

theorem step11_row_eq (u : Sharp10Block) (i : ℕ) :
    sharp10Row u i = step11Row u i := by
  simp only [sharp10Row,step11Row,step11_strip_eq]

theorem step11_sum_eq (u : Sharp10Block) (n : ℕ) :
    sharp10BlockSum u n = step11BlockSum u n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [sharp10BlockSum,step11BlockSum,ih,step11_row_eq]

theorem step11_block_eq {u : Step11Block} {r : Step11Results}
    (h : step11BlockSum u 55 = r) : sharp10BlockSum u 55 = r :=
  (step11_sum_eq u 55).trans h

end Selection
