import Run18BarrierConstant

/-! Use the paper's scale K_n rather than K_{n-1}. This costs no
additional asymptotic term on this side of the inequality. -/
noncomputable section
open Real Filter
open scoped Topology
namespace Selection

theorem barrier18_K_limit : Tendsto barrier18K atTop atTop := by
  have h : Tendsto (fun n : ℕ => 2*log (n:ℝ)) atTop atTop :=
    (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop
      (by norm_num : (0:ℝ) < 2)
  refine tendsto_atTop.mpr fun r => ?_
  filter_upwards [h.eventually (eventually_ge_atTop (r^2))] with n hn
  exact Real.le_sqrt_of_sq_le hn

def barrier18Main (n : ℕ) :=
  (barrier18K n + barrier18Z (barrier18K n))/bin18Lambda - 1 - log 2/2

theorem barrier18_main_le {m : ℕ} (hm : 0 < m) :
    barrier18Main m ≤ barrier18Main (m+1) := by
  by_cases ht : m = 1
  · subst m
    have hh : 0 ≤ barrier18K (1+1) + barrier18Z (barrier18K (1+1)) :=
      add_nonneg (sqrt_nonneg _) (barrier18_z_pos _)
    have he : barrier18K 1 + barrier18Z (barrier18K 1) = 0 := by
      simp [barrier18K,barrier18Z]
    unfold barrier18Main
    rw [he]
    exact sub_le_sub_right (sub_le_sub_right (div_le_div_of_nonneg_right hh bin18_lambda.le)
      _) _
  have hv : barrier18K m ≤ barrier18K (m+1) :=
    sqrt_le_sqrt (mul_le_mul_of_nonneg_left (log_le_log (Nat.cast_pos.mpr hm)
      (by exact_mod_cast (show m ≤ m+1 by omega))) (by norm_num))
  have hu : barrier18Z (barrier18K m) ≤ barrier18Z (barrier18K (m+1)) :=
    sqrt_le_sqrt (mul_le_mul_of_nonneg_left (log_le_log (barrier18_K_pos (by omega)) hv)
      (by norm_num))
  exact sub_le_sub_right (sub_le_sub_right
    (div_le_div_of_nonneg_right (add_le_add hv hu) bin18_lambda.le) _) _

theorem barrier18_asymptotic {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, ∀ a : ℝ, 1 < a → Barrier18Race (m+1) a →
      1/(a-1) < barrier18Main (m+1) + ε := by
  have hu := barrier18_E_limit.comp barrier18_K_limit
  have hv := barrier18_K_limit.const_mul_atTop bin18_lambda
  filter_upwards [eventually_gt_atTop 1,barrier18_K_limit.eventually (eventually_ge_atTop 1),
    hv.eventually (eventually_ge_atTop (2*barrier18B)),hu.eventually (gt_mem_nhds hε)]
    with m hm hk hl he
  intro a ha hr
  have hh := barrier18_constant_term (n := m+1) (by omega) ha hr hk hl
  exact hh.trans_le (add_le_add (barrier18_main_le (show 0 < m by omega)) (le_of_lt he))

end Selection
