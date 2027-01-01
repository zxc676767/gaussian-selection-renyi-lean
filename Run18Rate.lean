import Run18Log

/-! Sharp leading constant for the elementary sufficient envelope.
No converse threshold for actual optimizers is asserted. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {b : ℝ}

theorem peak18_log_lower (hb : 0 < b) (h : b ≤ 0.23) :
    π/4 ≤ b^2 * log (rankElementary (rankTail b)) := by
  have hs : 0 < √(2*π) := by positivity
  have he : 1 ≤ rankTail b * √(2*π) := by
    rw [←mul_le_mul_iff_of_pos_left hb,←mul_assoc,peak18_scaled hb,peak18Scale]
    have hm := mul_nonneg (show 0 ≤ 3*√b by positivity) hs.le
    nlinarith only [hm,h,pi_gt_three,sq_sqrt (by positivity : (0:ℝ) ≤ 2*π)]
  rw [rankElementary,log_mul (by linarith only [he] : rankTail b * √(2*π) ≠ 0)
    (exp_pos _).ne',log_exp]
  calc
    π/4 ≤ (peak18Scale b)^2/2 := by
      have hm := mul_self_le_mul_self (show 0 ≤ √(2*π)/2 by positivity)
        (show √(2*π)/2 ≤ peak18Scale b by unfold peak18Scale; exact le_add_of_nonneg_left (by positivity))
      nlinarith only [hm,sq_sqrt (by positivity : (0:ℝ) ≤ 2*π)]
    _ = b^2 * ((rankTail b)^2/2) := by rw [←peak18_scaled hb];ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (log_nonneg he)) (sq_nonneg _)

theorem peak18_envelope : Tendsto (fun b : ℝ => b^2 * log (rankElementary (rankTail b)))
    (𝓝[>] 0) (𝓝 (π/4)) := by
  have h : ∀ᶠ b : ℝ in 𝓝[>] 0, 0 < b ∧ b ≤ 0.23 :=
    Ioc_mem_nhdsGT (by norm_num : (0:ℝ) < 0.23)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds peak18_limit
    (h.mono fun _ hb => peak18_log_lower hb.1 hb.2)
    (h.mono fun _ hb => (peak18_log hb.1 hb.2).le)

end Selection

