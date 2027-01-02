import Run18WinningCost

/-! Vanishing mass forces escape of the tail offset. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection


theorem threshold18_L : Monotone shannon18L := by
  intro x y h
  exact neg_le_neg (Real.log_le_log (gaussianPhi_pos (-y)) (gaussianPhi_mono (neg_le_neg h)))

theorem threshold18_mono {k : ℝ} (hk : 0 < k) (m : ℕ) : Monotone (winning18Cost k m) := by
  intro x y h
  refine add_le_add ?_ le_rfl
  exact add_le_add (threshold18_L (mul_le_mul_of_nonneg_left h (by positivity)))
    (mul_le_mul_of_nonneg_left
      (threshold18_L (mul_le_mul_of_nonneg_left h (by positivity))) hk.le)

theorem threshold18_escape {ι : Type*} {F : Filter ι} {d x z : ι → ℝ}
    (j m : ℕ) (hz : Tendsto z F (𝓝 0)) (hp : ∀ᶠ i in F, 0 ≤ d i ∧ 0 ≤ x i ∧
      z i = winning18V j m (d i) (x i)) :
    Tendsto x F atTop := by
  have hi : Tendsto z F (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨hz,?_⟩
    filter_upwards [hp] with i h
    rw [h.2.2]
    exact (winning18_cost j m h.1 h.2.1).1
  have hl := tendsto_neg_atBot_atTop.comp (Real.tendsto_log_nhdsWithin_zero_right.comp hi)
  refine tendsto_atTop.2 (fun a => ?_)
  filter_upwards [hp,hl.eventually (eventually_gt_atTop
      (winning18Cost ((j:ℝ)+1) m a))] with i h h'
  by_contra! hm
  have hu := (winning18_cost j m h.1 h.2.1).2
  rw [← h.2.2] at hu
  exact (not_le.mpr h') (hu.trans (threshold18_mono (by positivity) m hm.le))

end Selection
