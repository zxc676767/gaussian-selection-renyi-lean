import Run18Dimension

/-! The sufficient constant in the scaled order variable can be made
arbitrarily close to π/4 from above. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

theorem peak18_asymptotic {C : ℝ} (hC : π/4 < C) :
    ∃ δ > (0:ℝ), ∀ (n : ℕ) [NeZero n] (a : ℝ), 1 < a → a ≤ 1+δ →
      C ≤ (a-1)^2 * log n → ∀ h ∈ Ioo 0 (log n), Peak18Exact n a h := by
  have H : ∀ᶠ b : ℝ in 𝓝[>] 0, peak18Rate b < C := peak18_limit.eventually (gt_mem_nhds hC)
  obtain ⟨δ,hδ,hsub⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp H
  refine ⟨min 0.23 δ,lt_min (by norm_num) hδ,?_⟩
  intro n inst a ha hb hn
  have hm := show a-1 ≤ min 0.23 δ by linarith only [hb]
  have hr : peak18Rate (a-1) < C := hsub ⟨sub_pos.mpr ha,(le_min_iff.mp hm).2⟩
  exact peak18_refined ha (by linarith only [(le_min_iff.mp hm).1]) (hr.le.trans hn)

theorem peak18_eventually {C : ℝ} (hC : π/4 < C) :
    ∃ N : ℕ, ∀ (n : ℕ) [NeZero n], N ≤ n → ∀ a : ℝ, 1 < a →
      C ≤ (a-1)^2 * log n → ∀ h ∈ Ioo 0 (log n), Peak18Exact n a h := by
  obtain ⟨δ,hδ,H⟩ := peak18_asymptotic hC
  refine ⟨⌈exp (4 / δ^2)⌉₊,?_⟩
  intro n inst hn a ha hC'
  rcases le_total a (1+δ) with h|h
  · exact H n a ha h hC'
  have ht : 4/δ^2 ≤ log n :=
    (le_log_iff_exp_le (Nat.cast_pos.mpr (NeZero.pos n))).mpr (Nat.ceil_le.mp hn)
  have hc := (div_le_iff₀ (sq_pos_of_pos hδ)).mp ht
  have hs : δ^2 ≤ (a-1)^2 := by
    simpa only [sq] using mul_self_le_mul_self hδ.le (show δ ≤ a-1 by linarith only [h])
  apply peak18_uniform ha
  rw [mul_comm]
  exact hc.trans (mul_le_mul_of_nonneg_left hs ((by positivity : 0 ≤ 4/δ^2).trans ht))

end Selection

