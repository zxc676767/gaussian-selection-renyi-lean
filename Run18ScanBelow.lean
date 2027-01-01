import Run18ScanScale

/-! Uniform lower comparison with every constant below lambda*. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection


theorem scan18_below {L : ℝ} (hL : L < bin18Lambda) :
    ∀ᶠ j : ℕ in atTop, L < barrier18K (j+3) * (ray18Tau (j+3)-1) := by
  have hv := scan18_scaled.comp (tendsto_add_atTop_nat 3)
  have hh : L*(1/bin18Lambda) < 1 := by
    rw [← mul_div_assoc,mul_one,div_lt_one bin18_lambda]
    exact hL
  rcases le_or_gt L 0 with h|h
  · exact Eventually.of_forall fun j => h.trans_lt (mul_pos
      (barrier18_K_pos (by omega : 1 < j+3)) (sub_pos.mpr (ray18_positive (by omega))))
  filter_upwards [scan18_reciprocal (by norm_num : (0:ℝ) < 1),
    (hv.const_mul L).eventually (gt_mem_nhds hh)] with j hj hu
  have hk := barrier18_K_pos (by omega : 1 < j+3)
  have hb := sub_pos.mpr (ray18_positive (by omega : 2 < j+3))
  change L*((barrier18Main (j+3)+1)/barrier18K (j+3)) < 1 at hu
  have ha := (mul_lt_mul_of_pos_left (div_lt_div_of_pos_right hj hk) h).trans hu
  rw [← mul_div_assoc,div_lt_one hk,← mul_div_assoc,mul_one,div_lt_iff₀ hb] at ha
  exact ha

end Selection
