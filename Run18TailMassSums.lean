import Run18TailMassLeader

/-! Bounds on the power sum after deleting an atom. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n : ℕ} {p : Fin n → ℝ} {j : Fin n} {x u h r m : ℝ}

theorem tailmass18_minor_sum (hp : Law p) (hu : 0 < u) (hr : 0 < r) (j : Fin n) :
    r^u*((1-p j)-((n-1:ℕ):ℝ)*(u*r)) ≤
      ∑ i ∈ Finset.univ.erase j, p i ^ (1+u) := by
  have ht : ∑ i ∈ Finset.univ.erase j, r^u*(p i-u*r) ≤
      ∑ i ∈ Finset.univ.erase j, p i ^ (1+u) :=
    Finset.sum_le_sum (fun i _ => tailmass18_minor (hp.1 i) hu hr)
  rwa [← Finset.mul_sum,Finset.sum_sub_distrib,tailmass18_rest hp,Finset.sum_const,
    nsmul_eq_mul,Finset.card_erase_of_mem (Finset.mem_univ j),Finset.card_univ,
    Fintype.card_fin] at ht

theorem tailmass18_major_sum (hp : Law p) (hu : 0 < u) (hl : 1-p j ≤ h) :
    ∑ i ∈ Finset.univ.erase j, p i ^ (1+u) ≤ h^u*(1-p j) := by
  rw [← tailmass18_rest hp,Finset.mul_sum]
  exact Finset.sum_le_sum (fun i hi => tailmass18_major (hp.1 i)
    ((tailmass18_each hp (Finset.mem_erase.mp hi).1).trans hl) hu)

theorem tailmass18_sum (hp : Law p) (hu : 0 < u) (he : entropy (1+u) p = h) (j : Fin n) :
    (∑ i ∈ Finset.univ.erase j, p i ^ (1+u)) + p j ^ (1+u) = exp (-(u*h)) := by
  rw [Finset.sum_erase_add _ _ (Finset.mem_univ j),tailmass18_power hp hu he]

end Selection
