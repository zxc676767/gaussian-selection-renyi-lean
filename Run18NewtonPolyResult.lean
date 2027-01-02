import Run18NewtonPolyRow

/-! The first M positive-degree power sums and the known size M reconstruct the monic polynomial, with no distinctness assumption. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

open Polynomial
variable {ι : Type*} {S : Finset ι} {N : ℕ}

theorem newtonpoly18_result (S : Finset ι) (a : ι → ℝ) (μ : ℕ → ℝ)
    (hp : ∀ j, 0 < j → j ≤ S.card → μ j = ∑ i ∈ S, (a i)^j) :
    newtonpoly18P S.card μ = signtaylor18P S a := by
  classical
  let f : S → ℝ := fun i => a i
  have he : ∀ j, 0 < j → j ≤ Fintype.card S → μ j = ∑ i : S, (f i)^j := by
    intro j hj h
    rw [Fintype.card_coe] at h
    rw [hp j hj h]
    exact (Finset.sum_attach S (fun i => (a i)^j)).symm
  have ht := newtonpoly18_all f μ he
  rw [Fintype.card_coe] at ht
  exact ht.trans (Finset.prod_attach S (fun i => X - C (a i)))

theorem newtonpoly18_exact (S : Finset ι) (a : ι → ℝ) :
    newtonpoly18P S.card (fun j => ∑ i ∈ S, (a i)^j) = signtaylor18P S a :=
  newtonpoly18_result S a _ fun _ _ _ => rfl

end Selection
