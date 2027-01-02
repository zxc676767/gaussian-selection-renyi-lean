import Run18NewtonMomMat
import Run18NewtonPolyResult
import Run18HermiteAlgResult

/-! Only the positive-order power sums through each list size enter the count. Values outside the stated ranges may be arbitrary. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

open Polynomial
variable {ι : Type*} {S : Finset ι} {N : ℕ}

def newtonmom18Count (M N : ℕ) (μ ν : ℕ → ℝ) :=
  let P := newtonpoly18P M μ
  let Q := newtonpoly18P N ν
  hermitealg18Answer P M Q N (newtonmom18Mat N Q ν)

theorem newtonmom18_count (S T : Finset ι) (a : ι → ℝ) (μ ν : ℕ → ℝ)
    (hμ : ∀ j, 0 < j → j ≤ S.card → μ j = ∑ i ∈ S, (a i)^j)
    (hν : ∀ j, 0 < j → j ≤ T.card → ν j = ∑ i ∈ T, (a i)^j) :
    newtonmom18Count S.card T.card μ ν = signties18Sum S T a := by
  have hm : newtonmom18Mat T.card (signtaylor18P T a) ν =
      fun q => hermitemom18Mat T a (fun x => q.eval x) T.card := by
    exact funext (newtonmom18_mat T a ν (fun j hj h => hν j hj h.le))
  unfold newtonmom18Count
  rw [newtonpoly18_result S a μ hμ,newtonpoly18_result T a ν hν]
  exact (congrArg (hermitealg18Answer (signtaylor18P S a) S.card
    (signtaylor18P T a) T.card) hm).trans (hermitealg18_answer S T a Finset.card_image_le)

end Selection
