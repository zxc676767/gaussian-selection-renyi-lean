import Run18RegimeGap

/-! The necessary price bound permits at most a factor of two in
total tail mass. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection


variable {n m l : ℕ} {p q v : Fin n → ℝ} {i j k w : Fin n}
  {a h b E x z r u s t c d : ℝ}

theorem spread18_mass (hb : 0 < b) (he : E ≤ 1/10) (hz : z ≤ E*b)
    (hx : 0 < x) (hg : 4*(1-E)*b ≤ x^2) (hu : 0 ≤ u)
    (hr : r ≤ (1+2*z/x^2)*u) : r ≤ 2*u := by
  have ht : 2*z/x^2 ≤ 1 := by
    rw [div_le_iff₀ (sq_pos_of_pos hx)]
    linarith only [hb,hz,hg,mul_le_mul_of_nonneg_right he hb.le]
  exact hr.trans (mul_le_mul_of_nonneg_right (by linarith only [ht]) hu)

theorem spread18_log (hr : 0 < r) (hu : 0 < u) (h : r ≤ 2*u) :
    log r-log u ≤ 1 := by
  have hl := log_le_log hr h
  rw [log_mul (by norm_num : (2:ℝ) ≠ 0) hu.ne'] at hl
  linarith only [hl,log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]

end Selection
