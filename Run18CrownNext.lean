import Run18BarrierDirect

/-! The two neighbouring Gaussian scales differ by at most one
throughout the large-scale regime. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection


variable {n : ℕ}

theorem crown18_mono (hn : 2 < n) : barrier18K (n-1) ≤ barrier18K n := by
  apply sqrt_le_sqrt
  exact mul_le_mul_of_nonneg_left (log_le_log
    (Nat.cast_pos.mpr (by omega : 0 < n-1)) (by exact_mod_cast Nat.sub_le n 1))
    (by norm_num)

theorem crown18_next (hn : 2 < n) (hk : 1 ≤ barrier18K (n-1)) :
    barrier18K n ≤ barrier18K (n-1)+1 := by
  have hp : 0 < ((n-1:ℕ):ℝ) := Nat.cast_pos.mpr (by omega)
  have hx : 0 < (n:ℝ) := Nat.cast_pos.mpr (by omega)
  have ht : (n:ℝ) / (n-1:ℕ) ≤ 2 := by
    rw [div_le_iff₀ hp]
    exact_mod_cast (show n ≤ 2*(n-1) by omega)
  have hh := log_le_sub_one_of_pos (div_pos hx hp)
  rw [log_div hx.ne' hp.ne'] at hh
  have hh' := barrier18_K_pos (by omega : 1 < n-1)
  apply le_of_sq_le_sq _ (by positivity)
  rw [barrier18_K_sq (by omega),add_sq,barrier18_K_sq (by omega)]
  linarith only [hk,ht,hh]

end Selection
