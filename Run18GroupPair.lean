import Run18GroupAtom

/-! The smaller of any two distinct label masses is bounded by
the Shannon entropy. Zeros do not require an open simplex. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection


variable {n : ℕ} {p : Fin n → ℝ} {i j : Fin n}

theorem group18_pair (hp : Law p) (hne : i ≠ j) : min (p i) (p j) ≤ mix18H p := by
  have hi (a b : Fin n) (h : a ≠ b) : p a + p b ≤ 1 := by
    have ht := Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.subset_univ ({a,b} : Finset (Fin n))) (f := p) (fun x _ _ => hp.1 x)
    simpa only [Finset.sum_pair h,hp.2] using ht
  have hh (a : Fin n) : min (p i) (p j) ≤ 1-p a := by
    by_cases h : a = i
    · subst a
      exact (min_le_right _ _).trans (le_sub_iff_add_le.mpr (hi j i hne.symm))
    exact (min_le_left _ _).trans (le_sub_iff_add_le.mpr (hi i a (Ne.symm h)))
  have hq (a : Fin n) : p a * min (p i) (p j) ≤ -(p a * log (p a)) := by
    rcases (hp.1 a).eq_or_lt with h|h
    · simp [← h]
    rw [← mul_neg]
    exact mul_le_mul_of_nonneg_left (by linarith only [hh a,log_le_sub_one_of_pos h]) h.le
  have h := Finset.sum_le_sum (s := Finset.univ) (fun a _ => hq a)
  simpa only [← Finset.sum_mul,hp.2,one_mul,Finset.sum_neg_distrib,mix18H] using h

theorem group18_weighted (hp : Law p) (hne : i ≠ j) {b δ : ℝ} (hb : 0 ≤ b)
    (hi : δ ≤ b*p i) (hj : δ ≤ b*p j) : δ ≤ b*mix18H p := by
  have hh := mul_le_mul_of_nonneg_left (group18_pair hp hne) hb
  rcases le_total (p i) (p j) with h|h
  · rw [min_eq_left h] at hh
    exact hi.trans hh
  rw [min_eq_right h] at hh
  exact hj.trans hh

end Selection
