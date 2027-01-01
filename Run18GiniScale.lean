import Run18RaceBand

noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {b d u y : ℝ}

theorem gini18_num (y u : ℝ) : race18W y u ≤ √u+2*√y := by
  have h : max (√y-√u) 0 ≤ √y := max_le (sub_le_self _ (sqrt_nonneg u)) (sqrt_nonneg y)
  have he := pow_le_pow_left₀ (le_max_right _ _) h 2
  apply sqrt_le_iff.mpr
  exact ⟨by positivity,by linarith only [he,sq_nonneg (√y),mul_nonneg (sqrt_nonneg u) (sqrt_nonneg y)]⟩

theorem gini18_small (hb : 0 < b) (hd : 0 < d) (ht : d ≤ 1/2) :
    2*b/√(rare18T b d) ≤ 2*√b := by
  have he := log_le_log hd ht
  rw [one_div,log_inv] at he
  have h : b ≤ rare18T b d := by
    unfold rare18T
    linarith only [mul_le_mul_of_nonneg_left he hb.le,mul_le_mul_of_nonneg_left
      (show 1/2 ≤ log 2 by linarith only [log_two_gt_d9]) hb.le]
  rw [div_le_iff₀ (sqrt_pos.mpr (hb.trans_le h))]
  have hx := mul_le_mul_of_nonneg_left (sqrt_le_sqrt h) (sqrt_nonneg b)
  rw [mul_self_sqrt hb.le] at hx
  linarith only [hx]

theorem gini18_large (hb : 0 < b) (ht : 1/2 ≤ d) :
    √(rare18T b d) ≤ 2*√b := by
  have he := log_le_log (by norm_num : (0:ℝ)<1/2) ht
  rw [one_div,log_inv] at he
  apply sqrt_le_iff.mpr
  refine ⟨by positivity,?_⟩
  unfold rare18T
  linarith only [sq_sqrt hb.le,mul_le_mul_of_nonneg_left he hb.le,
    mul_le_mul_of_nonneg_left (show log 2 ≤ 1 by linarith only [log_two_lt_d9]) hb.le,hb]

end Selection
