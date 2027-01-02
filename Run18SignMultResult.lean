import Run18SignMultProd

/-! The sum of prefix products of derivative sign factors gives the exact number of copies of a listed value. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

open Polynomial
variable {ι : Type*} {S : Finset ι} {f : ι → ℝ} {z : ℝ}

def signmult18L (p : ℝ[X]) (N : ℕ) (z : ℝ) :=
  ∑ j ∈ Finset.range N, signmult18Term p j z

theorem signmult18_result {i : ι} (hi : i ∈ S) (f : ι → ℝ) :
    signmult18L (signtaylor18P S f) S.card (f i) = (signmult18Count S f (f i) : ℝ) := by
  let r := signmult18Count S f (f i)
  have hr : r ≤ S.card := Finset.card_filter_le _ _
  have he : (Finset.range S.card).filter (fun j => j < r) = Finset.range r := by
    ext j
    simp only [Finset.mem_filter,Finset.mem_range]
    omega
  unfold signmult18L
  calc
    _ = ∑ j ∈ Finset.range S.card, (if j < r then (1 : ℝ) else 0) :=
      Finset.sum_congr rfl fun j _ => signmult18_term hi f j
    _ = _ := by rw [← Finset.sum_filter,he]; simp [r]

end Selection
