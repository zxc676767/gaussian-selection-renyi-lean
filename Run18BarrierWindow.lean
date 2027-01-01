import Run18BarrierDirect

/-! A root-free obstruction retaining the parameter in the Gaussian
tail bound. All quantities in the test are elementary. -/
noncomputable section
open Real
namespace Selection

def barrier18Cut (k z : ℝ) :=
  (bin18Lambda - (barrier18C/log 2)*(exp (-(z^2)/2)/(1+z^2) + 1/(1+k^2))) /
    (k+z) - 2/k^2

theorem barrier18_cut {m : ℕ} (hm : 1 < m) {z : ℝ} (hz : 0 ≤ z) :
    barrier18Cut (barrier18K m) z ≤ barrier18Bound m z := by
  have hh := log_pos (by norm_num : (1:ℝ) < 2)
  have hk := add_pos_of_pos_of_nonneg (barrier18_K_pos hm) hz
  have ht : 2/(barrier18K m)^2 = 1/log m := by
    rw [barrier18_K_sq (show 0 < m by omega),div_mul_eq_div_div]
    norm_num
  have he := barrier18_overshoot hz
  rw [barrier18_pdf] at he
  rw [barrier18Cut,barrier18Bound,ht,sub_le_sub_iff_right,div_mul_eq_div_div]
  apply div_le_div_of_nonneg_right _ hk.le
  rw [le_div_iff₀ hh,barrier18Error]
  have h : barrier18C/log 2*(exp (-(z^2)/2)/(1+z^2)+1/(1+(barrier18K m)^2))*log 2 =
      barrier18C*exp (-(z^2)/2)/(1+z^2) + barrier18C/(1+(barrier18K m)^2) := by
    rw [mul_right_comm,div_mul_cancel₀ _ hh.ne',mul_add,←mul_div_assoc,←mul_div_assoc,mul_one]
  rw [sub_mul,h]
  linarith only [he]

theorem barrier18_necessary {n : ℕ} [NeZero n] {a z : ℝ} (hn : 2 < n) (ha : 1 < a)
    (hr : Barrier18Race n a) (hz : 0 ≤ z) :
    barrier18Cut (barrier18K (n-1)) z < a-1 :=
  (barrier18_cut (show 1 < n-1 by omega) hz).trans_lt (barrier18_direct hn ha hr hz)

end Selection
