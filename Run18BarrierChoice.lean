import Run18BarrierTail

/-! The logarithmic choice of threshold and its error. -/
noncomputable section
open Real
namespace Selection

def barrier18Z (k : ℝ) := √(2*log k)

theorem barrier18_z_pos (k : ℝ) : 0 ≤ barrier18Z k := sqrt_nonneg _

theorem barrier18_z_sq {k : ℝ} (hk : 1 ≤ k) :
    (barrier18Z k)^2 = 2*log k :=
  sq_sqrt (mul_nonneg (by norm_num) (log_nonneg hk))

theorem barrier18_z_le {k : ℝ} (hk : 1 ≤ k) : barrier18Z k ≤ k := by
  have hp : 0 < k := lt_of_lt_of_le zero_lt_one hk
  apply le_of_sq_le_sq _ hp.le
  rw [barrier18_z_sq hk]
  linarith only [log_le_sub_one_of_pos hp,sq_nonneg (k-1)]

theorem barrier18_z_pdf {k : ℝ} (hk : 1 ≤ k) :
    exp (-((barrier18Z k)^2)/2) = 1/k := by
  have hp : 0 < k := lt_of_lt_of_le zero_lt_one hk
  rw [barrier18_z_sq hk,show -(2*log k)/2 = -log k by ring,
    exp_neg,exp_log hp,one_div]

theorem barrier18_z_loss {k : ℝ} (hk : 1 ≤ k) :
    exp (-((barrier18Z k)^2)/2)/(1+(barrier18Z k)^2) + 1/(1+k^2) ≤ 2/k := by
  have hp : 0 < k := lt_of_lt_of_le zero_lt_one hk
  rw [barrier18_z_pdf hk,show (2:ℝ) = 1+1 by norm_num,add_div]
  exact add_le_add (div_le_self (by positivity) (le_add_of_nonneg_right (sq_nonneg _)))
    (one_div_le_one_div_of_le hp (by nlinarith only [hk]))

end Selection
