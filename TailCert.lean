import LongNumeric

/-! Every logarithm bound is a consequence of log u ≤ u−1
applied after rescaling a positive integer power. -/
noncomputable section
open Real
namespace Selection

theorem log_floor_cert {x l : ℝ} (hx : 0 < x) (n k : ℕ) (hn : 0 < n)
    (h : n*l < k*(69314718/100000000) + 1 - 2^k/x^n) : l < log x := by
  have he := log_le_sub_one_of_pos (show (0:ℝ) < 2^k/x^n by positivity)
  rw [log_div (by positivity) (by positivity),log_pow,log_pow] at he
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ (n:ℝ) by exact_mod_cast hn.le)
  linarith [mul_le_mul_of_nonneg_left
    (show (69314718:ℝ)/100000000 ≤ log 2 by linarith [log_two_gt_d9])
    (Nat.cast_nonneg (α := ℝ) k)]

theorem log_ceil_cert {x l : ℝ} (hx : 0 < x) (n k : ℕ) (hn : 0 < n)
    (h : k*(693147181/1000000000) + x^n/2^k - 1 < n*l) : log x < l := by
  have he := log_le_sub_one_of_pos (show (0:ℝ) < x^n/2^k by positivity)
  rw [log_div (by positivity) (by positivity),log_pow,log_pow] at he
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ (n:ℝ) by exact_mod_cast hn.le)
  linarith [mul_le_mul_of_nonneg_left
    (show log 2 ≤ (693147181:ℝ)/1000000000 by linarith [log_two_lt_d9])
    (Nat.cast_nonneg (α := ℝ) k)]

theorem tail_log_floors :
    0.774 < log 2.17 ∧ 0.848 < log 2.34 ∧ 0.95 < log 2.6 ∧
    1.022 < log 2.8 ∧ 1.081 < log 2.95 ∧ 1.0982 < log 3 := by
  exact ⟨log_floor_cert (by norm_num) 8 9 (by decide) (by norm_num),
    log_floor_cert (by norm_num) 4 5 (by decide) (by norm_num),
    log_floor_cert (by norm_num) 3 4 (by decide) (by norm_num),
    log_floor_cert (by norm_num) 2 3 (by decide) (by norm_num),
    log_floor_cert (by norm_num) 7 11 (by decide) (by norm_num),
    log_floor_cert (by norm_num) 5 8 (by decide) (by norm_num)⟩

end Selection
