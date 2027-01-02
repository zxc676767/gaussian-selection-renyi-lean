import Run18RungBase

/-! Exact two-way comparison at any pair of counts. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection


variable {d j k r s : ℕ} {x m : ℝ}

theorem rung18_scale (hr : 0 < r) (hs : r < s) : 0 < (log s-log r)*2 :=
  mul_pos (sub_pos.mpr (log_lt_log (Nat.cast_pos.mpr hr) (Nat.cast_lt.mpr hs))) (by norm_num)

theorem rung18_left (hm : 0 < m) (hr : 0 < r) (hs : r < s) :
    rung18P m r ≤ rung18P m s ↔ m ≤ rung18Cut r s := by
  rw [← sub_nonpos,rung18_factor hm hr (hr.trans hs),← mul_assoc,
    ← mul_zero ((log s-log r)*2),mul_le_mul_iff_of_pos_left (rung18_scale hr hs),sub_nonpos,
    log_le_log_iff hm (rung18_positive hr (hr.trans hs))]

theorem rung18_right (hm : 0 < m) (hr : 0 < r) (hs : r < s) :
    rung18P m s ≤ rung18P m r ↔ rung18Cut r s ≤ m := by
  rw [← sub_nonneg,rung18_factor hm hr (hr.trans hs),← mul_assoc,
    mul_nonneg_iff_of_pos_left (rung18_scale hr hs),sub_nonneg,
    log_le_log_iff (rung18_positive hr (hr.trans hs)) hm]

theorem rung18_tie (hm : 0 < m) (hr : 0 < r) (hs : r < s) :
    rung18P m r = rung18P m s ↔ m = rung18Cut r s := by
  rw [le_antisymm_iff,rung18_left hm hr hs,rung18_right hm hr hs,le_antisymm_iff]

end Selection
