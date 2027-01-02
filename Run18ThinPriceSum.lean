import Run18ThinPriceWin

/-! The expected correction counts only positive-mass followers other than the specified one. -/
noncomputable section
open Real Set Filter MeasureTheory ProbabilityTheory
open scoped Topology
namespace Selection

variable {n : ℕ} {p c : Fin n → ℝ} {i j k : Fin n} {L t z x s : ℝ}

theorem thinprice18_sum (hi : i ∈ star18Set p j) (L : ℝ) :
    Integrable (thinprice18S p j i L) (gaussianSpace n) ∧
    (∫ v, thinprice18S p j i L v ∂gaussianSpace n) =
      (((star18Set p j).card - 1 : ℕ) : ℝ) * exp (-(L^2)/3) := by
  have he (k) (hk : k ∈ (star18Set p j).erase i) := thinprice18_integral
    (Finset.mem_erase.mp hi).1 (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
    (Finset.mem_erase.mp hk).1.symm L
  have ha (k) (hk : k ∈ (star18Set p j).erase i) := (he k hk).1
  unfold thinprice18S
  refine ⟨integrable_finset_sum _ ha,?_⟩
  rw [integral_finset_sum _ ha,Finset.sum_congr rfl (fun k hk => (he k hk).2),
    Finset.sum_const,Finset.card_erase_of_mem hi,nsmul_eq_mul]

end Selection
