import Run18TraceShannon

/-! Uniform control of the entropy remainder, including zero coordinates. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection


theorem continuity18_excess {t : ℝ} (ht : 0 ≤ t) :
    exp (-t) ≤ 1-t+t^2 := by
  have h := Real.add_one_le_exp (-t)
  have he := mul_le_mul_of_nonneg_left (Real.add_one_le_exp t) (Real.exp_pos (-t)).le
  rw [← exp_add,neg_add_cancel,exp_zero] at he
  nlinarith only [he,mul_le_mul_of_nonneg_left h ht]

theorem continuity18_tilt {t : ℝ} (ht : 0 ≤ t) :
    t ≤ exp (t/2) := by
  have hc : 2 ≤ exp 1 := by simpa only [one_add_one_eq_two] using Real.add_one_le_exp 1
  have hl : t/2 ≤ exp (t/2-1) := by simpa using Real.add_one_le_exp (t/2-1)
  have hh := mul_le_mul hc hl (div_nonneg ht (by norm_num)) (Real.exp_pos _).le
  rw [← exp_add,show 1+(t/2-1)=t/2 by ring] at hh
  linarith only [hh]

theorem continuity18_second {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    x*(log x)^2 ≤ 1 := by
  rcases hx.1.eq_or_lt with h|h
  · rw [← h,zero_mul]
    exact zero_le_one
  have ht := neg_nonneg.mpr (Real.log_nonpos hx.1 hx.2)
  have h' := pow_le_pow_left₀ ht (continuity18_tilt ht) 2
  rw [neg_sq,sq (exp _),← exp_add,add_halves,exp_neg,exp_log h] at h'
  exact (mul_le_mul_of_nonneg_left h' hx.1).trans_eq (mul_inv_cancel₀ h.ne')

end Selection
