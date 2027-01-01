import Run18QuotaPair

/-! Merging every label except the first two into the second label
changes each probability by at most n times the largest omitted mass. -/
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology
namespace Selection


variable {n : ℕ} {p : Fin n → ℝ} {i j : Fin n} {u d : ℝ}

theorem quota18_distance (hp : Law p) (hij : i ≠ j) (hd : 0 ≤ d)
    (ht : ∀ k, k ≠ i → k ≠ j → p k ≤ d) :
    dist p (quota18Vec i j (1-p i)) ≤ n*d := by
  let q := quota18Vec i j (1-p i)
  have hq : Law q := quota18_vec_law i j
    ⟨sub_nonneg.mpr (law_le_one hp i), sub_le_self _ (hp.1 i)⟩
  obtain ⟨hi,_,ho⟩ := quota18_values hij (1-p i)
  have hn : (1:ℝ) ≤ n := by exact_mod_cast Nat.succ_le_of_lt (Nat.zero_le i.val |>.trans_lt i.isLt)
  have hk (k : Fin n) (h : k ≠ j) : |p k-q k| ≤ d := by
    by_cases hx : k = i
    · subst k
      simpa only [q,hi,sub_sub_cancel,sub_self,abs_zero] using hd
    simpa only [q,ho k hx h,sub_zero,abs_of_nonneg (hp.1 k)] using ht k hx h
  apply (dist_pi_le_iff (mul_nonneg (Nat.cast_nonneg n) hd)).mpr
  intro k
  change dist (p k) (q k) ≤ _
  rw [Real.dist_eq]
  by_cases h : k = j
  · subst k
    have he : ∑ k ∈ Finset.univ.erase j, (p k-q k) = -(p j-q j) := by
      apply eq_neg_of_add_eq_zero_left
      rw [Finset.sum_erase_add _ _ (Finset.mem_univ j), Finset.sum_sub_distrib, hp.2, hq.2,
        sub_self]
    rw [← abs_neg (p j-q j),← he]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ _k ∈ Finset.univ.erase j, d :=
        Finset.sum_le_sum (fun k hm => hk k (Finset.mem_erase.mp hm).1)
      _ ≤ ∑ _k : Fin n, d :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) (fun _ _ _ => hd)
      _ = _ := by simp
  exact (hk k h).trans (le_mul_of_one_le_left hd hn)

end Selection
