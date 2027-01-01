import Ball12Kernel
import Pi12Bounds

noncomputable section
open Real
namespace Selection

theorem ball12_scale {x d : ℝ} {m : ℤ} (hx : 0 ≤ x) (hd : 0 < d) (hm : 0 ≤ (m:ℝ)+1)
    (he : x^2*(d*π) = 1)
    (hl : ((m:ℝ)-1)^2*(d*π) ≤ (ball12S:ℝ)^2)
    (hu : (ball12S:ℝ)^2 ≤ ((m:ℝ)+1)^2*(d*π)) :
    (Ball12.mk m 1).Valid x := by
  have hdp := mul_pos hd pi_pos
  have hs := ball12_pos
  have h : ((ball12S:ℝ)*x)^2*(d*π) = (ball12S:ℝ)^2 := by
    rw [mul_pow,mul_assoc,he,mul_one]
  rw [←h] at hl hu
  have h₁ := le_of_pow_le_pow_left₀ (by decide : (2:ℕ) ≠ 0) (mul_nonneg hs.le hx)
    (le_of_mul_le_mul_right hl hdp)
  have h₂ := le_of_pow_le_pow_left₀ (by decide : (2:ℕ) ≠ 0) hm
    (le_of_mul_le_mul_right hu hdp)
  simp only [Ball12.Valid,abs_le,Int.cast_one]
  constructor <;> linarith only [h₁,h₂]

set_option maxHeartbeats 900000 in
theorem ball12_constants : Ball12Constants := by
  obtain ⟨l,u⟩ := pi12_bounds
  constructor
  · unfold ball12Lambda
    refine ball12_scale (d := 4) (by positivity) (by norm_num) (by norm_num) ?_ ?_ ?_
    · rw [div_pow,one_pow,mul_pow,Real.sq_sqrt pi_pos.le]
      rw [show (2:ℝ)^2=4 by norm_num,one_div,inv_mul_cancel₀ (by positivity)]
    · norm_num [ball12S]
      linarith only [u]
    · norm_num [ball12S]
      linarith only [l]
  · unfold ball12Nu scoreNormalConst
    refine ball12_scale (d := 12*192^2) (by positivity) (by norm_num) (by norm_num) ?_ ?_ ?_
    · rw [div_pow,div_pow,one_pow,mul_pow,Real.sq_sqrt (by positivity),Real.sq_sqrt (by norm_num)]
      field_simp
      ring
    · norm_num [ball12S]
      linarith only [u]
    · norm_num [ball12S]
      linarith only [l]

end Selection
