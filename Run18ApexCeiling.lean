import Run18DaggerSize

/-! A uniform support cap with an effective order restriction. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

theorem apex18_residual {b : ℝ} (hb : 0 < b) (hu : b ≤ 1/5) :
    b*log (2*π*dagger18Z/b) < 1 := by
  have hz := floor18_z_pos.trans dagger18_point.bounds.1
  have hx : 10*π*dagger18Z < exp 5 := by
    have hh : 27/10 < exp 1 := by linarith only [exp_one_gt_d9]
    have hl := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 27/10) hh.le 5
    have he : exp (5:ℝ) = exp 1 ^ (5:ℕ) := by
      simp
    linarith only [mul_lt_mul_of_pos_right pi_lt_four hz,dagger18_point.bounds.2.1,hl,he]
  have hp : 0 < 10*π*dagger18Z := by positivity
  have h₁ := (log_lt_iff_lt_exp hp).mpr hx
  have ht : 0 < 1/(5*b) := by positivity
  have h₂ := log_le_sub_one_of_pos ht
  have he : b*(1/(5*b)) = 1/5 := by field_simp;ring
  rw [show 2*π*dagger18Z/b = (10*π*dagger18Z)*(1/(5*b)) by field_simp;ring,
    log_mul hp.ne' ht.ne']
  linarith only [mul_lt_mul_of_pos_left h₁ hb,mul_le_mul_of_nonneg_left h₂ hb.le,he,hu]

theorem apex18_ceiling {b : ℝ} (hb : b ∈ Ioc (0:ℝ) (1/5)) :
    2*b*log (dagger18Size b) < 4 := by
  apply (dagger18_size hb.1).1.trans_lt
  exact max_lt (by norm_num) (by linarith only [apex18_residual hb.1 hb.2,
    dagger18_point.bounds.2.1])

end Selection
