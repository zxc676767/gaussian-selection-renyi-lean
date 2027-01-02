import PowerGain

/-! Tangency of a positive power in logarithmic coordinates. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection


variable {n m l : ℕ} {p q : Fin n → ℝ} {a b c d s r t u z w : ℝ}

theorem exchangerate18_log (hs : 0 < s) (ht : 0 < t) (b : ℝ) :
    t^b*(b*(log s-log t)) ≤ s^b-t^b := by
  have h := mul_le_mul_of_nonneg_left (add_one_le_exp (b*(log s-log t)))
    (rpow_pos_of_pos ht b).le
  have he : t^b*exp (b*(log s-log t)) = s^b := by
    rw [rpow_def_of_pos ht,rpow_def_of_pos hs,← exp_add]
    congr 1
    ring
  rw [mul_add,he,mul_one] at h
  linarith only [h]

theorem exchangerate18_tail (hr : 0 < r) (hu : 0 < u) (hs : 0 < s) (ht : 0 < t)
    (hb : 0 < b) (hd : log s-log t = log r-log u + z) :
    b*t^b*(r*z+(r-u)) ≤ r*(s^b-t^b) := by
  have h1 := Real.log_le_sub_one_of_pos (div_pos hu hr)
  rw [log_div hu.ne' hr.ne',le_sub_iff_add_le,le_div_iff₀ hr] at h1
  have h2 : r*z+(r-u) ≤ r*(log s-log t) := by
    rw [hd]
    linarith only [h1]
  apply (mul_le_mul_of_nonneg_left h2 (mul_pos hb (rpow_pos_of_pos ht b)).le).trans
  linarith only [mul_le_mul_of_nonneg_left (exchangerate18_log hs ht b) hr.le]

end Selection
