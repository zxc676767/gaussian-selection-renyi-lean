import Rank8Elementary
import Mathlib.Data.Real.Pi.Bounds

/-! A logarithmic form of the sufficient dimension bound. -/
noncomputable section
open Real Set
namespace Selection

def peak18Scale (b : ℝ) := 3*√b + √(2*π)/2
def peak18Rate (b : ℝ) := b^2 + b + (peak18Scale b)^2/2

variable {b : ℝ}

theorem peak18_scaled (hb : 0 < b) : b * rankTail b = peak18Scale b := by
  have hs := sqrt_pos.mpr hb
  have he : b/√b = √b := (div_eq_iff hs.ne').mpr (mul_self_sqrt hb.le).symm
  unfold rankTail rankR peak18Scale
  calc
    b * (3/√b + √(2*π)/(2*b)) = 3*(b/√b) + √(2*π)/2 := by
      rw [mul_add,←mul_div_assoc,mul_comm b (3:ℝ),mul_div_assoc]
      rw [←mul_div_assoc b, mul_comm (2:ℝ) b, mul_div_mul_left _ _ hb.ne']
    _ = _ := by rw [he]

theorem peak18_scale_le (hb : 0 < b) (h : b ≤ 0.23) :
    0 < peak18Scale b ∧ peak18Scale b ≤ 2.7 := by
  have hp : √(2*π) ≤ 2.52 := (sqrt_le_iff).mpr ⟨by norm_num,by linarith only [pi_lt_d2]⟩
  have ht : √b ≤ 0.48 := (sqrt_le_iff).mpr ⟨by norm_num,by linarith only [h]⟩
  unfold peak18Scale
  exact ⟨by positivity,by linarith only [hp,ht]⟩

theorem peak18_rate_le (hb : 0 < b) (h : b ≤ 0.23) : peak18Rate b < 4 := by
  obtain ⟨hu,hv⟩ := peak18_scale_le hb h
  unfold peak18Rate
  nlinarith only [h,mul_self_le_mul_self hb.le h,mul_self_le_mul_self hu.le hv]

theorem peak18_prefactor (hb : 0 < b) (h : b ≤ 0.23) :
    rankTail b * √(2*π) < exp (1 + 1/b) := by
  have hp : √(2*π) ≤ 2.52 := (sqrt_le_iff).mpr ⟨by norm_num,by linarith only [pi_lt_d2]⟩
  obtain ⟨_,hc⟩ := peak18_scale_le hb h
  have he : (7:ℝ) < exp 2 := by
    rw [show (2:ℝ) = 1+1 by norm_num,exp_add]
    nlinarith only [exp_one_gt_d9]
  have hl : 1/b ≤ exp (1/b-1) := by linarith only [add_one_le_exp (1/b-1)]
  calc
    rankTail b * √(2*π) < 7 / b := by
      rw [lt_div_iff₀ hb,mul_comm _ b,←mul_assoc,peak18_scaled hb]
      have hm := mul_le_mul hc hp (sqrt_nonneg _) (by norm_num)
      linarith only [hm]
    _ = 7 * (1/b) := by ring
    _ ≤ 7 * exp (1/b-1) := mul_le_mul_of_nonneg_left hl (by norm_num)
    _ < exp 2 * exp (1/b-1) := mul_lt_mul_of_pos_right he (exp_pos _)
    _ = exp (1+1/b) := by rw [←exp_add];congr 1;ring

end Selection

