import Run18Small

/-! Elementary upper bound on the prefactor of the dimension cutoff. -/
noncomputable section
open Real
namespace Selection
variable {b : ℝ}

theorem sharp18_radius_eq (hb : 0 < b) :
    sharp18Radius b = 4/√π + √π/(2*b) := by
  unfold sharp18Radius peak18Floor
  field_simp
  ring

theorem sharp18_prefactor (hb : 0 < b) (h : b ≤ 0.23) :
    sharp18Radius b * √(2*π) < exp (1.8+0.23/b) := by
  have h1 : (1.77:ℝ) ≤ √π := (le_sqrt (by norm_num) pi_pos.le).mpr
    (by linarith only [pi_gt_d2])
  have h2 : √π ≤ 1.78 := (sqrt_le_iff).mpr ⟨by norm_num,by linarith only [pi_lt_d2]⟩
  have h3 : √(2*π) ≤ 2.51 := (sqrt_le_iff).mpr ⟨by norm_num,by linarith only [pi_lt_d2]⟩
  have h4 : 4/√π ≤ 2.26 := (div_le_iff₀ (by positivity)).mpr (by linarith only [h1])
  have hp : b * sharp18Radius b ≤ 1.41 := by
    rw [sharp18_radius_eq hb,mul_add,
      show b*(√π/(2*b)) = √π/2 by field_simp; ring]
    linarith only [mul_le_mul h h4 (by positivity) (by norm_num),h2]
  have he : 15.5 < exp 2.8 := by
    have h5 : 2.71 ≤ exp 1 := by linarith only [exp_one_gt_d9]
    have h6 : 2.12 ≤ exp 0.8 := by
      linarith only [quadratic_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 0.8)]
    rw [show (2.8:ℝ) = 1+1+0.8 by norm_num,exp_add,exp_add]
    linarith only [mul_le_mul (mul_self_le_mul_self (by norm_num) h5) h6
      (by norm_num) (by positivity)]
  have hl : 0.23/b ≤ exp (0.23/b-1) := by linarith only [add_one_le_exp (0.23/b-1)]
  calc
    _ < 15.5 * (0.23/b) := by
      rw [←mul_div_assoc,lt_div_iff₀ hb,mul_comm _ b,←mul_assoc]
      linarith only [mul_le_mul hp h3 (sqrt_nonneg _) (by norm_num)]
    _ ≤ 15.5 * exp (0.23/b-1) := mul_le_mul_of_nonneg_left hl (by norm_num)
    _ < exp 2.8 * exp (0.23/b-1) := mul_lt_mul_of_pos_right he (exp_pos _)
    _ = exp (1.8+0.23/b) := by rw [←exp_add];congr 1;ring

end Selection
