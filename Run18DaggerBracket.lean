import Run18FloorHalf

/-! Parameterize the interior tangency by d = v - 1. -/
noncomputable section
open Real Set
namespace Selection

def dagger18B (d : ℝ) := (1-d)*(1+d^2)+2*d*(1+d)*log d

theorem dagger18_bracket : ∃ d ∈ Ioo (1/8:ℝ) (1/4), dagger18B d = 0 := by
  have hl : 0 < dagger18B (1/8) := by
    unfold dagger18B
    rw [one_div,log_inv,show (8:ℝ) = 2^(3:ℕ) by norm_num,log_pow]
    push_cast
    linarith only [Real.log_two_lt_d9]
  have hr : dagger18B (1/4) < 0 := by
    unfold dagger18B
    rw [one_div,log_inv,show (4:ℝ) = 2^(2:ℕ) by norm_num,log_pow]
    push_cast
    linarith only [Real.log_two_gt_d9]
  have hc : ContinuousOn dagger18B (Icc (1/8) (1/4)) := by
    intro d hd
    have ht : 0 < d := lt_of_lt_of_le (by norm_num : (0:ℝ)<1/8) hd.1
    apply ContinuousAt.continuousWithinAt
    unfold dagger18B
    fun_prop (disch := exact ht.ne')
  obtain ⟨d,hd,he⟩ := intermediate_value_Icc' (by norm_num : (1/8:ℝ) ≤ 1/4) hc
    (show (0:ℝ) ∈ Icc (dagger18B (1/4)) (dagger18B (1/8)) from ⟨hr.le,hl.le⟩)
  exact ⟨d,⟨lt_of_le_of_ne hd.1 (by rintro h;rw [←h] at he;exact hl.ne' he),
    lt_of_le_of_ne hd.2 (by rintro h;rw [h] at he;exact hr.ne he)⟩,he⟩

end Selection
