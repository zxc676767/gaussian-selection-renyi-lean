import Nat12Run
import Min12Rec

noncomputable section
open Set Real MeasureTheory Filter ProbabilityTheory
open scoped Topology
namespace Selection

def nat12Den (D N : ℕ) := D^(N-1)*(2*N).factorial
def nat12RowDen (D j : ℕ) := D^j*(2*j+1).factorial

theorem nat12_row_den (D j : ℕ) :
    (nat12RowDen D (j+1):ℝ) =
      D*(2*(j:ℝ)+3)*(2*(j:ℝ)+2)*(nat12RowDen D j:ℝ) := by
  rw [nat12RowDen,nat12RowDen,show 2*(j+1)+1 = (2*j+1)+1+1 by omega,
    Nat.factorial_succ,Nat.factorial_succ,pow_succ]
  push_cast
  ring

theorem nat12_sum_den (D j : ℕ) :
    (nat12Den D (j+1):ℝ) = (2*(j:ℝ)+2)*(nat12RowDen D j:ℝ) := by
  rw [nat12Den,nat12RowDen,show 2*(j+1) = 2*j+1+1 by omega,
    Nat.add_sub_cancel,Nat.factorial_succ]
  push_cast
  ring

theorem nat12_base_den (D j : ℕ) (F : ℕ → ℝ) (hf : F 0 = 0) :
    (nat12Den D (j+1):ℝ)*F j =
      D*(2*(j:ℝ)+1)*(2*(j:ℝ)+2)*((nat12Den D j:ℝ)*F j) := by
  cases j with
  | zero => simp [hf]
  | succ k =>
    rw [nat12_sum_den,nat12_sum_den,nat12_row_den]
    push_cast
    ring

theorem nat12_den_pos {D : ℕ} (hD : 0 < D) (N : ℕ) : 0 < (nat12Den D N:ℝ) := by
  unfold nat12Den
  positivity

theorem nat12_sign (j : ℕ) :
    (-1:ℝ)^j = if j%2=0 then 1 else -1 := by
  have hh : j%2 = 0 ∨ j%2 = 1 := by omega
  calc
    _ = (-1:ℝ)^(j%2+2*(j/2)) := by rw [Nat.mod_add_div]
    _ = _ := by
      rw [pow_add,pow_mul]
      rcases hh with h|h <;> norm_num [h]

end Selection
