import Run18BarrierMass
import Run18BinaryGap

/-! The entropy cost of distinguishing the exception is at most log 2,
uniformly in the orientation of the row. -/
noncomputable section
open Real Set
namespace Selection

variable {x b : ℝ}

theorem floor18_log (hx : 0 < x) :
    -(x * log x) ≤ x * log 2 + 1/2 - x := by
  have ht := log_le_sub_one_of_pos (show 0 < (1/2)/x by positivity)
  rw [log_div (by norm_num) hx.ne',one_div,log_inv] at ht
  have h := mul_le_mul_of_nonneg_right ht hx.le
  rw [sub_mul ((2:ℝ)⁻¹/x),div_mul_cancel₀ _ hx.ne'] at h
  linarith only [h]

theorem floor18_binary (hx : x ∈ Ioo (0:ℝ) 1) : bin18H x ≤ log 2 := by
  unfold bin18H
  linarith only [floor18_log hx.1,floor18_log (sub_pos.mpr hx.2)]

theorem floor18_rem (hx : x ∈ Ioo (0:ℝ) 1) (hb : 0 < b) :
    0 ≤ x-x^(1+b) ∧ x-x^(1+b) ≤ b*(-(x*log x)) := by
  rw [Real.rpow_add hx.1,Real.rpow_one]
  have hl := Real.rpow_le_one hx.1.le hx.2.le hb.le
  have hu := add_one_le_exp (log x*b)
  rw [Real.rpow_def_of_pos hx.1] at hl ⊢
  constructor
  · linarith only [mul_le_mul_of_nonneg_left hl hx.1.le]
  linarith only [mul_le_mul_of_nonneg_left hu hx.1.le]

theorem floor18_expand {m : ℕ} (hm : 0 < m) (hx : x ∈ Ioo (0:ℝ) 1) (b : ℝ) :
    twoPower 1 m (1+b) x =
      x^(1+b) + (1-x)^(1+b)*exp (-(b*log m)) := by
  have ht := sub_pos.mpr hx.2
  have hp : 0 < (m:ℝ) := Nat.cast_pos.mpr hm
  rw [twoPower,Nat.cast_one,div_one,one_mul,Real.div_rpow ht.le hp.le,
    Real.rpow_add hp,Real.rpow_one,div_mul_eq_div_div,←mul_div_assoc,mul_div_cancel₀ _ hp.ne',
    div_eq_mul_inv,Real.rpow_def_of_pos hp,exp_neg,mul_comm b (log _)]

end Selection
