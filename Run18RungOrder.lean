import Run18RungBase

/-! The intersection level is strictly increasing in each count. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection


variable {d j k r s : ℕ} {x m : ℝ}

theorem rung18_increase (hr : 0 < r) : StrictMono (rung18Cut r) := by
  intro j k hj
  have hp : 0 < (r:ℝ) := Nat.cast_pos.mpr hr
  exact mul_lt_mul_of_pos_left
    (Real.sqrt_lt_sqrt (by positivity) (mul_lt_mul_of_pos_left (Nat.cast_lt.mpr hj) hp))
    (exp_pos _)

theorem rung18_swap (r s : ℕ) : rung18Cut r s = rung18Cut s r := by
  rw [rung18Cut,rung18Cut,mul_comm (r:ℝ)]

theorem rung18_step (hr : 0 < r) (hs : r < s) :
    rung18Next r < rung18Next s := by
  apply lt_of_lt_of_le (rung18_increase hr (show r+1 < s+1 by omega))
  rw [rung18Next,rung18_swap r,rung18_swap s]
  exact (rung18_increase (Nat.succ_pos s)).monotone hs.le

end Selection
