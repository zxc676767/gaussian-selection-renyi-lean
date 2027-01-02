import Run18StartBandResult

/-! The same lower entropy interval works for every larger order and all smaller dimensions down to three. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

variable {a : ℝ}

theorem startsupport18_d (hn : 3 ≤ n) (hm : n ≤ m) :
    startband18D n ≤ startband18D m := by
  have hp : 0 < (↑(n-1:ℕ):ℝ) := by exact_mod_cast (by omega : 0 < n-1)
  have hl := Real.log_le_log hp (Nat.cast_le.mpr (Nat.sub_le_sub_right hm 1))
  unfold startband18D
  gcongr

theorem startsupport18_mono (hn : 3 ≤ n) (hm : n ≤ m) (ha : 1 < a) (hb : a ≤ α) :
    startband18H m a ≤ startband18H n α := by
  have hd : 1 ≤ startband18D n := by
    unfold startband18D
    linarith [Real.sqrt_nonneg (2*log (↑(n-1:ℕ):ℝ))]
  have he := Real.log_le_log (zero_lt_one.trans_le hd) (startsupport18_d hn hm)
  have hp := Real.log_nonneg hd
  have hj := sub_pos.mpr ha
  have hs : startband18T n α ≤ startband18T m a := by
    unfold startband18T
    gcongr
    exact mul_nonneg (by norm_num) (hp.trans he)
  unfold startband18H
  exact Real.log_le_log (by positivity) (by gcongr)

end Selection
