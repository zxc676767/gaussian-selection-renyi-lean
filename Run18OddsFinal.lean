import Run18OddsLog

/-! An effective sufficient constant valid in every dimension.
Only the vanishing-order improvement uses a small-order hypothesis. -/
noncomputable section
open Real Set
namespace Selection

variable {n : ℕ} [NeZero n] {a : ℝ}

theorem peak18_all (ha : 1 < a) (hn : 2.01 ≤ (a-1)^2 * log n) :
    ∀ h ∈ Ioo 0 (log n), Peak18Exact n a h := by
  rcases le_total a 1.23 with hs|hs
  · have h := peak18_cost_le (sub_pos.mpr ha) (by linarith only [hs])
    exact peak18_improved ha hs (h.le.trans hn)
  have hr : Peak18Range n a := by
    by_cases ht : n = 3
    · refine Or.inl (Or.inl ?_)
      by_contra! h
      rw [ht] at hn
      have hu : log (↑(3 : ℕ) : ℝ) ≤ 2 := by
        have hv := log_le_sub_one_of_pos (show 0 < (3:ℝ) by norm_num)
        norm_num
        linarith only [hv]
      have hb : (a-1)^2 ≤ 1 := by
        nlinarith only [mul_self_le_mul_self (sub_nonneg.mpr ha.le)
          (show a-1 ≤ 1 by linarith only [h])]
      have hv : (a-1)^2 * log (↑(3 : ℕ) : ℝ) ≤ 2 :=
        (mul_le_mul_of_nonneg_left hu (sq_nonneg _)).trans (by linarith only [hb])
      exact (by norm_num : ¬(2.01:ℝ) ≤ 2) (hn.trans hv)
    exact Or.inr (Or.inr ⟨ht,hs⟩)
  exact fun _ hh => peak18_exact ha hh hr

theorem peak18_improved_limit {C : ℝ} (hC : π/8 < C) :
    ∃ N : ℕ, ∀ (n : ℕ) [NeZero n], N ≤ n → ∀ a : ℝ, 1 < a →
      C ≤ (a-1)^2 * log n → ∀ h ∈ Ioo 0 (log n), Peak18Exact n a h := by
  have H := peak18_cost_limit.eventually (gt_mem_nhds hC)
  obtain ⟨ε,hε,hsub⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp H
  let δ := min 0.23 ε
  have hδ : 0 < δ := lt_min (by norm_num) hε
  refine ⟨⌈exp (2.01 / δ^2)⌉₊,?_⟩
  intro n inst hn a ha hC'
  rcases le_total (a-1) δ with h|h
  · have ht : peak18Cost (a-1) < C := hsub ⟨sub_pos.mpr ha,h.trans (min_le_right _ _)⟩
    exact peak18_improved ha (by linarith only [h.trans (min_le_left (0.23:ℝ) ε)]) (ht.le.trans hC')
  have ht : 2.01/δ^2 ≤ log n :=
    (le_log_iff_exp_le (Nat.cast_pos.mpr (NeZero.pos n))).mpr (Nat.ceil_le.mp hn)
  have hc := (div_le_iff₀ (sq_pos_of_pos hδ)).mp ht
  have hs : δ^2 ≤ (a-1)^2 := by simpa only [sq] using mul_self_le_mul_self hδ.le h
  apply peak18_all ha
  rw [mul_comm]
  exact hc.trans (mul_le_mul_of_nonneg_left hs ((by positivity : 0 ≤ 2.01/δ^2).trans ht))

end Selection

