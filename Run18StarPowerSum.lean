import Run18StarRateSum

/-! Return to the full tail, with zero coordinates included. -/
noncomputable section
open Real Set Filter MeasureTheory ProbabilityTheory
open scoped Topology
namespace Selection

variable {n : ℕ} {p : Fin n → ℝ} {j : Fin n} {x z : ℝ}

theorem star18_pairs_le (p : Fin n → ℝ) (j : Fin n) : star18Pairs p j ≤ (n:ℝ)^2 := by
  have h := Finset.card_le_univ (star18Set p j)
  rw [Fintype.card_fin] at h
  unfold star18Pairs
  rw [sq]
  exact mul_le_mul (by exact_mod_cast h)
    (by exact_mod_cast (Nat.sub_le (star18Set p j).card 1).trans h)
    (by positivity) (by positivity)

theorem star18_erase (hp : Law p) (j : Fin n) :
    star18Cost p j = ∑ i ∈ Finset.univ.erase j, √2 * bin18G (p i) := by
  unfold star18Cost star18Set
  refine Finset.sum_subset (Finset.erase_subset_erase j (Finset.subset_univ _)) ?_
  intro i hi hm
  have h : ¬0 < p i := fun hh =>
    hm (Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hi).1,mem_positiveSupport.mpr hh⟩)
  rw [show p i = 0 from le_antisymm (le_of_not_gt h) (hp.1 i)]
  simp [bin18G]

theorem star18_succ {p : Fin (n+1) → ℝ} (hp : Law p) :
    star18Cost p 0 = ∑ i : Fin n, √2 * bin18G (p i.succ) := by
  rw [star18_erase hp,Finset.sum_erase_eq_sub (Finset.mem_univ _),Fin.sum_univ_succ]
  ring

end Selection
