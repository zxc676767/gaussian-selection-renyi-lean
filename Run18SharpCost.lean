import Run18SharpFactor

/-! The small-order sufficient cost is a single quadratic. -/
noncomputable section
open Real
namespace Selection

def sharp18Cost (b : ℝ) := π/8 + ((1.8+8/π)*b^2 + 2.23*b)

variable {b : ℝ}

theorem sharp18_square (hb : 0 < b) :
    (sharp18Radius b)^2/2 = π/(8*b^2) + 2/b + 8/π := by
  rw [sharp18_radius_eq hb,add_sq,div_pow,div_pow,sq_sqrt pi_pos.le]
  have he : 2 * (4/√π) * (√π/(2*b)) = 4/b := by field_simp;ring
  rw [he]
  ring

theorem sharp18_log (hb : 0 < b) (h : b ≤ 0.23) :
    b^2 * log (rankElementary (sharp18Radius b)) < sharp18Cost b := by
  have ht : 0 < sharp18Radius b := by rw [sharp18_radius_eq hb]; positivity
  have he : 0 < sharp18Radius b * √(2*π) := by positivity
  have hf := log_lt_log he (sharp18_prefactor hb h)
  rw [log_exp] at hf
  rw [rankElementary,log_mul he.ne' (exp_pos _).ne',log_exp]
  calc
    _ < b^2 * ((1.8+0.23/b) + (sharp18Radius b)^2/2) :=
      mul_lt_mul_of_pos_left (add_lt_add_right hf _) (sq_pos_of_pos hb)
    _ = sharp18Cost b := by
      rw [sharp18_square hb,sharp18Cost]
      field_simp
      ring

theorem sharp18_cost (hb : 0 < b) (h : b ≤ 0.23) : sharp18Cost b < 1.14 := by
  have hf : 1.8+8/π ≤ 4.35 := by
    have hp : 8/π ≤ 2.55 := (div_le_iff₀ pi_pos).mpr (by linarith only [pi_gt_d2])
    linarith only [hp]
  have ht : b^2 ≤ 0.23^2 := pow_le_pow_left₀ hb.le h 2
  unfold sharp18Cost
  linarith only [h,pi_lt_d2,mul_le_mul hf ht (sq_nonneg _) (by norm_num)]

end Selection
