import Run18NewtonMomMod
import Run18HermiteMomExpand

/-! Every matrix entry follows from power sums of positive orders strictly below the family size once the polynomial is known. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

open Polynomial
variable {ι : Type*} {S : Finset ι} {N : ℕ}

def newtonmom18Mat (N : ℕ) (P : ℝ[X]) (μ : ℕ → ℝ) (q : ℝ[X]) :=
  hermitemom18H N fun j =>
    newtonmom18Trace N P (fun k => if k = 0 then (N : ℝ) else μ k) (q * X^j)

theorem newtonmom18_mat (S : Finset ι) (a : ι → ℝ) (μ : ℕ → ℝ)
    (hp : ∀ j, 0 < j → j < S.card → μ j = ∑ i ∈ S, (a i)^j) (q : ℝ[X]) :
    newtonmom18Mat S.card (signtaylor18P S a) μ q =
      hermitemom18Mat S a (fun x => q.eval x) S.card := by
  have hμ (j : ℕ) (hj : j < S.card) :
      (if j = 0 then (S.card : ℝ) else μ j) = ∑ i ∈ S, (a i)^j := by
    split
    next he => simp [he]
    next he => exact hp j (Nat.pos_of_ne_zero he) hj
  unfold newtonmom18Mat hermitemom18Mat
  apply congrArg (hermitemom18H S.card)
  funext j
  rw [newtonmom18_trace S a _ hμ]
  simp only [eval_mul,eval_pow,eval_X]

end Selection
