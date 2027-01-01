import Run18BarrierRace

/-! An elementary necessary lower bound on the order. No search in
the order parameter is used. -/
noncomputable section
open Real Set
namespace Selection

theorem barrier18_exp {b l : ℝ} (hb : 0 < b) (hl : 0 < l) :
    b < (b+1/l)*(1-exp (-(b*l))) := by
  have hg := Real.add_one_lt_exp (mul_pos hb hl).ne'
  have ht : b*l < (b*l+1)*(1-exp (-(b*l))) := by
    have h : (b*l+1)*exp (-(b*l)) < 1 := by
      rw [exp_neg,← div_eq_mul_inv]
      exact (div_lt_one (exp_pos _)).mpr hg
    linarith only [h]
  apply lt_of_mul_lt_mul_right _ hl.le
  rw [mul_right_comm,add_mul,one_div,inv_mul_cancel₀ hl.ne']
  exact ht

theorem barrier18_K_pos {m : ℕ} (hm : 1 < m) : 0 < barrier18K m :=
  sqrt_pos.mpr (mul_pos (by norm_num) (log_pos (by exact_mod_cast hm)))

def barrier18Bound (m : ℕ) (z : ℝ) :=
  (bin18Lambda * log 2 - barrier18Error (barrier18K m) z) /
    (log 2*(barrier18K m+z)) - 1/log m

theorem barrier18_direct {n : ℕ} [NeZero n] {a z : ℝ} (hn : 2 < n) (ha : 1 < a)
    (hr : Barrier18Race n a) (hz : 0 ≤ z) :
    barrier18Bound (n-1) z < a-1 := by
  have hm : 1 < n-1 := by omega
  have hk := add_pos_of_pos_of_nonneg (barrier18_K_pos hm) hz
  have hh := log_pos (by norm_num : (1:ℝ) < 2)
  have hl := log_pos (show (1:ℝ) < ↑(n-1 : ℕ) by exact_mod_cast hm)
  have hu := barrier18_exp (sub_pos.mpr ha) hl
  have ht := barrier18_test hn ha hr z hz
  have hf := sub_pos.mpr (exp_lt_one_iff.mpr (neg_neg_of_pos (mul_pos (sub_pos.mpr ha) hl)))
  rw [barrier18Bound,sub_lt_iff_lt_add,(div_lt_iff₀ (mul_pos hh hk))]
  apply lt_of_mul_lt_mul_right _ hf.le
  refine ht.trans_lt ?_
  rw [mul_assoc (a-1) (log 2),mul_right_comm (a-1+1/log (↑(n-1 : ℕ) : ℝ))]
  exact mul_lt_mul_of_pos_right hu (mul_pos hh hk)

end Selection
