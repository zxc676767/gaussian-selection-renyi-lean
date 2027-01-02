import Run18SignTiesFiber
import Run18SignIndicatorResult
import Run18SignMultResult

/-! Summing the two sign expressions over the distinct local values counts all global winners in a subfamily. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

open Polynomial
variable {ι : Type*} {S : Finset ι} {f : ι → ℝ} {z : ℝ}

def signties18Sum (S T : Finset ι) (f : ι → ℝ) :=
  ∑ z ∈ T.image f, signindicator18I (signtaylor18P S f) S.card z *
    signmult18L (signtaylor18P T f) T.card z

open Classical in
theorem signties18_result {T : Finset ι} (hT : T ⊆ S) (f : ι → ℝ) :
    signties18Sum S T f = ((T.filter fun i => ∀ k ∈ S, f k ≤ f i).card : ℝ) := by
  classical
  let g := signindicator18I (signtaylor18P S f) S.card
  calc
    _ = ∑ z ∈ T.image f, g z * (signmult18Count T f z : ℝ) := by
      refine Finset.sum_congr rfl fun z hz => ?_
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hz
      rw [signmult18_result hi f]
    _ = ∑ i ∈ T, g (f i) := signties18_fiber T f g
    _ = ∑ i ∈ T, (if ∀ k ∈ S, f k ≤ f i then (1 : ℝ) else 0) :=
      Finset.sum_congr rfl fun _ hi => signindicator18_result (hT hi) f
    _ = _ := by rw [← Finset.sum_filter]; simp

end Selection
