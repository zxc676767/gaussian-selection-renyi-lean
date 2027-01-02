import Run18NewtonMomCount

/-! A decision functional on two finite vectors. Entry j contains the power sum of order j+1. No candidate value is an input. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

open Polynomial
variable {ι : Type*} {S : Finset ι} {N : ℕ}

def newtonmom18Input {N : ℕ} (v : Fin N → ℝ) (j : ℕ) :=
  if h : j-1 < N then v ⟨j-1,h⟩ else 0

def newtonmom18Finite {M N : ℕ} (v : Fin M → ℝ) (w : Fin N → ℝ) :=
  newtonmom18Count M N (newtonmom18Input v) (newtonmom18Input w)

theorem newtonmom18_input (S : Finset ι) (a : ι → ℝ) (v : Fin S.card → ℝ)
    (hv : ∀ j, v j = ∑ i ∈ S, (a i)^(j.val+1)) :
    ∀ j, 0 < j → j ≤ S.card → newtonmom18Input v j = ∑ i ∈ S, (a i)^j := by
  intro j hj hs
  rw [newtonmom18Input,dif_pos (by omega : j-1 < S.card),hv]
  simp only [Nat.sub_add_cancel hj]

open Classical in
theorem newtonmom18_result {T : Finset ι} (hT : T ⊆ S) (a : ι → ℝ)
    (v : Fin S.card → ℝ) (w : Fin T.card → ℝ)
    (hv : ∀ j, v j = ∑ i ∈ S, (a i)^(j.val+1))
    (hw : ∀ j, w j = ∑ i ∈ T, (a i)^(j.val+1)) :
    newtonmom18Finite v w = ((T.filter fun i => ∀ k ∈ S, a k ≤ a i).card : ℝ) := by
  rw [newtonmom18Finite,newtonmom18_count S T a _ _ (newtonmom18_input S a v hv)
    (newtonmom18_input T a w hw),signties18_result hT]

end Selection
