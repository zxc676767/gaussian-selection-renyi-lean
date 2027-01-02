import Run18SignTaylorPoly

/-! A nonzero real polynomial with nonnegative coefficients cannot vanish at a positive argument. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

open Polynomial
variable {ι : Type*} {S : Finset ι} {f : ι → ℝ} {z : ℝ}

theorem signtaylor18_pos {p : ℝ[X]} (hp : p ≠ 0)
    (hc : ∀ j, 0 ≤ p.coeff j) (hz : 0 < z) : 0 < p.eval z := by
  rw [eval_eq_sum_range]
  refine Finset.sum_pos' (fun j _ => mul_nonneg (hc j) (pow_nonneg hz.le _))
    ⟨p.natDegree,Finset.mem_range.mpr (Nat.lt_succ_self _),?_⟩
  have hn : p.coeff p.natDegree ≠ 0 := leadingCoeff_ne_zero.mpr hp
  exact mul_pos (lt_of_le_of_ne (hc _) hn.symm) (pow_pos hz _)

theorem signtaylor18_le (hz : (signtaylor18P S f).eval z = 0)
    (hc : ∀ j ∈ Finset.range S.card, 0 ≤ (taylor z (signtaylor18P S f)).coeff (j+1)) :
    ∀ i ∈ S, f i ≤ z := by
  have he : taylor z (signtaylor18P S f) ≠ 0 := by
    intro h
    exact (signtaylor18_monic S f).ne_zero
      (taylor_injective z (h.trans (map_zero (taylor z)).symm))
  have hp : ∀ j, 0 ≤ (taylor z (signtaylor18P S f)).coeff j := by
    rintro (_|j)
    · rw [taylor_coeff_zero,hz]
    by_cases hj : j < S.card
    · exact hc j (Finset.mem_range.mpr hj)
    rw [coeff_eq_zero_of_natDegree_lt (by rw [natDegree_taylor,signtaylor18_degree]; omega)]
  intro i hi
  by_contra! h
  have hm := signtaylor18_pos he hp (sub_pos.mpr h)
  rw [taylor_eval_sub,signtaylor18_zero hi] at hm
  exact (lt_irrefl _) hm

end Selection
