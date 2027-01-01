import Run18OddsSeries

/-! A finite remainder for the elementary sufficient envelope. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {b : ℝ}

theorem peak18_remainder (hb : 0 < b) (h : b ≤ 1/25) :
    0 < log (rankElementary (peak18Radius b)) - peak18Main b ∧
    log (rankElementary (peak18Radius b)) - peak18Main b ≤ 12*b/π := by
  rw [peak18_expansion hb h,add_sub_cancel_left]
  have hp : 0 < 12*b/π := by positivity
  exact ⟨log_pos (by linarith only [hp]),by
    linarith only [log_le_sub_one_of_pos (by positivity : 0 < 1+12*b/π)]⟩

theorem peak18_remainder_limit : Tendsto
    (fun b : ℝ => log (rankElementary (peak18Radius b)) -
      (π/(8*b^2) + 3/b - log b)) (𝓝[>] 0) (𝓝 peak18Origin) := by
  have ht : Tendsto (fun b : ℝ => peak18Origin + log (1+12*b/π))
      (𝓝[>] 0) (𝓝 peak18Origin) := by
    have hc : ContinuousAt (fun b : ℝ => peak18Origin + log (1+12*b/π)) 0 := by
      fun_prop (disch := norm_num)
    simpa [ContinuousWithinAt] using (hc.continuousWithinAt (s := Ioi (0:ℝ)))
  refine ht.congr' ?_
  filter_upwards [Ioc_mem_nhdsGT (by norm_num : (0:ℝ) < 1/25)] with b hb
  rw [peak18_expansion hb.1 hb.2,peak18Main]
  ring

theorem peak18_pretest {n : ℕ} [NeZero n] {a : ℝ} (ha : 1 < a) (hs : a ≤ 1.04)
    (hn : peak18Main (a-1) + 12*(a-1)/π < log n) :
    ∀ h ∈ Ioo 0 (log n), Peak18Exact n a h := by
  have hb := sub_pos.mpr ha
  have hr : 0 < peak18Radius (a-1) := lt_max_of_lt_right (by positivity)
  have he : 0 < rankElementary (peak18Radius (a-1)) := by unfold rankElementary; positivity
  apply peak18_joint_test ha
  apply (log_lt_log_iff he (Nat.cast_pos.mpr (NeZero.pos n))).mp
  linarith only [hn,(peak18_remainder hb (by linarith only [hs])).2]

end Selection

