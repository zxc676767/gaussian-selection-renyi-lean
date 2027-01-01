import Run18BarrierWindow
import Run18BarrierChoice

/-! A necessary condition with the first two terms explicit. -/
noncomputable section
open Real
namespace Selection

def barrier18B := 2*(barrier18C/log 2) + 4

theorem barrier18_B_pos : 0 < barrier18B := by
  have hh := log_pos (by norm_num : (1:ℝ) < 2)
  unfold barrier18B barrier18C
  positivity

theorem barrier18_gap {k : ℝ} (hk : 1 ≤ k) :
    bin18Lambda - barrier18B/k ≤ barrier18Cut k (barrier18Z k)*(k+barrier18Z k) := by
  have hp : 0 < k := lt_of_lt_of_le zero_lt_one hk
  have hu := add_pos_of_pos_of_nonneg hp (barrier18_z_pos k)
  have hh := log_pos (by norm_num : (1:ℝ) < 2)
  have hc : 0 ≤ barrier18C/log 2 := by unfold barrier18C;positivity
  have h1 := mul_le_mul_of_nonneg_left (barrier18_z_loss hk) hc
  have h2 : 2/k^2*(k+barrier18Z k) ≤ 4/k := by
    refine (mul_le_mul_of_nonneg_left (add_le_add_left (barrier18_z_le hk) k)
      (show 0 ≤ (2:ℝ)/k^2 by positivity)).trans_eq ?_
    field_simp
    ring
  rw [barrier18Cut,sub_mul,div_mul_cancel₀ _ hu.ne',barrier18B,add_div]
  rw [←mul_div_assoc (barrier18C/log 2) 2 k,mul_comm (barrier18C/log 2) 2] at h1
  linarith only [h1,h2]

theorem barrier18_two_terms {n : ℕ} [NeZero n] {a : ℝ}
    (hn : 2 < n) (ha : 1 < a) (hr : Barrier18Race n a)
    (hk : 1 ≤ barrier18K (n-1)) :
    bin18Lambda - barrier18B / barrier18K (n-1) <
      (a-1)*(barrier18K (n-1) + barrier18Z (barrier18K (n-1))) := by
  have hz := barrier18_z_pos (barrier18K (n-1))
  exact (barrier18_gap hk).trans_lt (mul_lt_mul_of_pos_right
    (barrier18_necessary hn ha hr hz) (add_pos_of_pos_of_nonneg
      (barrier18_K_pos (show 1 < n-1 by omega)) hz))

end Selection
