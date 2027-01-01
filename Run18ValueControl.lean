import Run18ValueScale

noncomputable section
open Real ProbabilityTheory
namespace Selection

theorem value18_constant : 0 < barrier18C := by
  unfold barrier18C
  positivity

theorem value18_hazard {m : ℕ} (hm : 1 < m) :
    barrier18C*barrier18K m ≤ m * gaussianOmega (value18L (barrier18K m)) := by
  rw [←value18_density hm,←gaussianPhi_mul_omega]
  exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (gaussianOmega_pos _).le
    (gaussianPhi_lt_one _).le) (Nat.cast_nonneg _)

theorem value18_loss {m : ℕ} (hm : 1 < m) :
    m * clip10U (value18L (barrier18K m)) ≤ 2*barrier18C/barrier18K m := by
  have hk : 0 < barrier18K m :=
    sqrt_pos.mpr (mul_pos (by norm_num) (log_pos (by exact_mod_cast hm)))
  have hu : 0 ≤ value18L (barrier18K m) := sqrt_nonneg _
  refine (mul_le_mul_of_nonneg_left (barrier18_overshoot hu) (Nat.cast_nonneg _)).trans ?_
  rw [←mul_div_assoc,value18_density hm,div_le_div_iff₀ (by positivity) hk]
  have h : (barrier18K m)^2 ≤ 2*(1+(value18L (barrier18K m))^2) := by
    linarith only [(value18_sq hk).2]
  linarith only [mul_le_mul_of_nonneg_left h value18_constant.le]

end Selection
