import Run18NewtonRowsTag
import Run18NewtonRowsPower

/-! Summing the integral power sums over the integer cube gives the moments of the full candidate table. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

variable {upper : Bool}

def newtonrows18Global (upper : Bool) (n : ℕ) (α h : ℝ) (j : ℕ) :=
  ∑ b ∈ newtonrows18Keys n, newtonrows18Power upper n b.1 b.2.1 b.2.2 α h j

theorem newtonrows18_global (ha : 1 < α) (upper : Bool) (n : ℕ) (h : ℝ) (j : ℕ) :
    newtonrows18Global upper n α h j =
      ∑ I ∈ rootfull18Index upper n α h, (signrows18Score upper α h I)^j := by
  classical
  rw [← Finset.sum_fiberwise_of_maps_to (fun I _ => newtonrows18_key I)]
  refine Finset.sum_congr rfl fun b _ => ?_
  rcases b with ⟨k,l,m⟩
  rw [newtonrows18_fiber]
  exact newtonrows18_power ha upper n k l m h j

theorem newtonrows18_total (ha : 1 < α) (upper : Bool) (n : ℕ) (h : ℝ) :
    ⌊newtonrows18Global upper n α h 0⌋₊ = (rootfull18Index upper n α h).card := by
  rw [newtonrows18_global ha]
  simp

end Selection
