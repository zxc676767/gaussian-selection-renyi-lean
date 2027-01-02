import Run18StarBoundPrice

/-! The sum of nonnegative gains exceeds their largest value by at
most the sum of pairwise overlaps. The empty family is included. -/
noncomputable section
open Set Real MeasureTheory ProbabilityTheory
namespace Selection

variable {n : ℕ} {p : Fin n → ℝ} {i j : Fin n}

def star18Row (s : Finset (Fin n)) (a : Fin n → ℝ) (i : Fin n) :=
  ∑ k ∈ s.erase i, min (a i) (a k)

theorem star18_row_nonneg {s : Finset (Fin n)} {a : Fin n → ℝ}
    (ha : ∀ k ∈ s, 0 ≤ a k) (hi : i ∈ s) : 0 ≤ star18Row s a i :=
  Finset.sum_nonneg fun _ hk => le_min (ha _ hi) (ha _ (Finset.mem_erase.mp hk).2)

theorem star18_overlap (s : Finset (Fin n)) (a : Fin n → ℝ) {z : ℝ}
    (ha : ∀ k ∈ s, 0 ≤ a k) (hz : 0 ≤ z) (hb : ∀ k ∈ s, a k ≤ z) :
    ∑ k ∈ s, a k ≤ z + ∑ k ∈ s, star18Row s a k := by
  rcases s.eq_empty_or_nonempty with h|h
  · simpa [h] using hz
  obtain ⟨k,hk,hmax⟩ := Finset.exists_max_image s a h
  have he : star18Row s a k = ∑ i ∈ s.erase k, a i := by
    apply Finset.sum_congr rfl
    intro i hi
    exact min_eq_right (hmax i (Finset.mem_erase.mp hi).2)
  have hr : star18Row s a k ≤ ∑ i ∈ s, star18Row s a i :=
    Finset.single_le_sum (fun _ hi => star18_row_nonneg ha hi) hk
  rw [he] at hr
  rw [←Finset.sum_erase_add s a hk,add_comm]
  exact add_le_add (hb k hk) hr

end Selection
