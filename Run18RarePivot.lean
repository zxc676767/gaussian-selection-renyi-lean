import Run18DaggerUnique

noncomputable section
open Real
namespace Selection

def rare18S := √dagger18Z
def rare18A := rare18S*dagger18D
def rare18D := rare18A^2

theorem rare18_s : 1 < rare18S ∧ rare18S^2 = dagger18Z := by
  have h := dagger18_point.high
  have he : (1:ℝ)^2 < dagger18Z := by linarith only [h]
  have hz : 0 < dagger18Z := by linarith only [h]
  exact ⟨(Real.lt_sqrt zero_le_one).mpr he,Real.sq_sqrt hz.le⟩

theorem rare18_a : 0 < rare18A ∧ rare18A < rare18S := by
  have hp := zero_lt_one.trans rare18_s.1
  exact ⟨mul_pos hp dagger18_point.lower,mul_lt_of_lt_one_right hp
    (by linarith only [dagger18_point.upper])⟩

theorem rare18_d : 0 < rare18D ∧ rare18D = dagger18Z*dagger18D^2 ∧
    rare18D < dagger18Z := by
  have he : rare18D = dagger18Z*dagger18D^2 := by
    rw [rare18D,rare18A,mul_pow,rare18_s.2]
  exact ⟨sq_pos_of_pos rare18_a.1,he,
    (pow_lt_pow_left₀ rare18_a.2 rare18_a.1.le (by decide : (2:ℕ) ≠ 0)).trans_eq rare18_s.2⟩

theorem rare18_contact :
    exp (-(rare18D+dagger18Z)/2) = dagger18D ∧
    floor18A (rare18D+dagger18Z) = rare18A*(rare18S+rare18A) := by
  have hp := dagger18_point
  have h := hp.lower
  have ht := floor18_z_pos.trans hp.bounds.1
  have he : exp (-(rare18D+dagger18Z)/2) = dagger18D := by
    rw [rare18_d.2.1,show -(dagger18Z*dagger18D^2+dagger18Z)/2 =
      -(dagger18Z*(1+dagger18D^2)/2) by ring,hp.zero,exp_neg,exp_log (by positivity)]
    exact (eq_inv_of_mul_eq_one_left hp.critical).symm
  refine ⟨he,?_⟩
  rw [floor18A,he,rare18A]
  have hv := hp.critical
  rw [←rare18_s.2] at hv
  linarith only [hv]

end Selection
