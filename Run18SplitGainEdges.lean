import Run18SplitGainLog
import Run18SplitGainTurn

/-! Opposite signs at the first admissible mass and at equal unit mass. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection


variable {c t u x y m : ℝ}

theorem splitgain18_lower (hc : 1 < c) : splitgain18D c √c < 0 := by
  have hh : 1 < √c := by simpa only [sqrt_one] using sqrt_lt_sqrt zero_le_one hc
  exact (splitgain18_fall hc.le (left_mem_Icc.mpr hh.le)
    (right_mem_Icc.mpr hh.le) hh).trans_eq (splitgain18_one hc.le)

theorem splitgain18_top (hc : 1 ≤ c) : splitgain18M c c = c+1 := by
  have hp := zero_lt_one.trans_le hc
  rw [splitgain18M,mul_div_cancel₀ _ hp.ne']

theorem splitgain18_higher (hc : 1 < c) : 0 < splitgain18D c c := by
  have hp := zero_lt_one.trans hc
  have ha : splitgain18A c c = 1 := by
    rw [splitgain18A,splitgain18_top hc.le,div_self (by positivity)]
  have he : splitgain18D c c = log c*splitgain18L c := by
    rw [splitgain18D,ha,shiftpair18F,shiftpair18F,shiftpair18F,one_div,log_inv,log_one,
      splitgain18L]
    field_simp
    ring
  rw [he]
  exact mul_pos (log_pos hc) (splitgain18_log hc)

theorem splitgain18_bottom (hc : 1 ≤ c) : splitgain18M c √c = 2*√c := by
  have hp := zero_lt_one.trans_le hc
  have he : c/√c = √c := (div_eq_iff (sqrt_pos.mpr hp).ne').mpr (mul_self_sqrt hp.le).symm
  rw [splitgain18M,← mul_div_assoc,mul_one,he]
  ring

end Selection
