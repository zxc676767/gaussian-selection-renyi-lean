import Run18Scale

/-! An explicit upper bound on the logarithmic size of the exceptional
dimensions, including the leading constant of the sufficient test. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {b : ℝ}

theorem peak18_log (hb : 0 < b) (h : b ≤ 0.23) :
    b^2 * log (rankElementary (rankTail b)) < peak18Rate b := by
  have ht : 0 < rankTail b := by unfold rankTail rankR; positivity
  have he : 0 < rankTail b * √(2*π) := by positivity
  have hf := log_lt_log he (peak18_prefactor hb h)
  rw [log_exp] at hf
  rw [rankElementary,log_mul he.ne' (exp_pos _).ne',log_exp]
  calc
    _ < b^2 * ((1+1/b) + (rankTail b)^2/2) :=
      mul_lt_mul_of_pos_left (add_lt_add_right hf _) (sq_pos_of_pos hb)
    _ = peak18Rate b := by
      unfold peak18Rate
      rw [←peak18_scaled hb]
      field_simp
      ring

theorem peak18_rate_cont : Continuous peak18Rate := by
  unfold peak18Rate peak18Scale
  fun_prop

theorem peak18_rate_zero : peak18Rate 0 = π/4 := by
  simp only [peak18Rate,peak18Scale,sqrt_zero,mul_zero,zero_add,div_pow,
    sq_sqrt (by positivity : (0:ℝ) ≤ 2*π)]
  ring

theorem peak18_limit : Tendsto peak18Rate (𝓝[>] 0) (𝓝 (π/4)) := by
  rw [←peak18_rate_zero]
  exact peak18_rate_cont.continuousAt.continuousWithinAt

theorem peak18_log_test {n : ℕ} [NeZero n] {a : ℝ}
    (ha : 1 < a) (hs : a ≤ 1.23) (hn : peak18Rate (a-1) ≤ (a-1)^2 * log n) :
    rankQRange n a := by
  have hb := sub_pos.mpr ha
  have hr : 0 < rankTail (a-1) := by unfold rankTail rankR; positivity
  have he : 0 < rankElementary (rankTail (a-1)) := by unfold rankElementary; positivity
  apply rank_elementary_Q ha
  apply (log_lt_log_iff he (Nat.cast_pos.mpr (NeZero.pos n))).mp
  exact lt_of_mul_lt_mul_left ((peak18_log hb (by linarith)).trans_le hn) (sq_nonneg _)

end Selection

