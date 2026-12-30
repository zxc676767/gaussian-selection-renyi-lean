import Mathlib.Data.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

noncomputable section
open Real Set
namespace Selection

theorem long_log_three : (1098:ℝ)/1000 < log 3 := by
  have h := log_le_sub_one_of_pos (show (0:ℝ)< 2^19 / 3^12 by norm_num)
  rw [log_div (by norm_num) (by norm_num), log_pow,log_pow] at h
  norm_num at h
  linarith [log_two_gt_d9]

theorem long_log_size {m : ℝ} (hm : 12 ≤ m) :
    log (m+1) + 1 ≤ 3*m/10 := by
  have h := log_le_sub_one_of_pos (show (0:ℝ)< (m+1)/2^4 by linarith)
  rw [log_div (by linarith) (by norm_num), log_pow] at h
  norm_num at h
  linarith [log_two_lt_d9]

theorem long_log_segment {r : ℝ} (hl : 0 ≤ r) (hu : r ≤ 1) :
    598/1000 + r/2 < log (2+r) := by
  have ht := strictConcaveOn_log_Ioi.concaveOn.2
    (show (2:ℝ) ∈ Ioi 0 by norm_num) (show (3:ℝ) ∈ Ioi 0 by norm_num)
    (sub_nonneg.mpr hu) hl (sub_add_cancel 1 r)
  simp only [smul_eq_mul, show (1-r)*2 + r*3 = 2+r by ring] at ht
  have h₂ : (598:ℝ)/1000 < log 2 := by linarith [log_two_gt_d9]
  rcases hl.eq_or_lt with h|h
  · subst r
    simpa using h₂
  linarith [mul_le_mul_of_nonneg_left h₂.le (sub_nonneg.mpr hu),
    mul_lt_mul_of_pos_left long_log_three h]

theorem long_log_base {t : ℝ} (ht : 15/8 ≤ t) : 598/1000 < log t := by
  have hh := log_le_sub_one_of_pos (show (0:ℝ)<2/t by
    exact div_pos (by norm_num) (by linarith))
  rw [log_div (by norm_num) (by linarith)] at hh
  have h : 2/t ≤ 16/15 := (div_le_iff₀ (by linarith : 0 < t)).mpr (by linarith)
  linarith [log_two_gt_d9]

theorem long_numeric {m x : ℝ} (hm : 12 ≤ m) (hg : m-x ≤ 5/4) (hu : x/2 ≤ m) :
    m^2/2 + 3*m/10 + (7/8 + max (-(m-x)) 0 / 2)*m <
      m^2 * log (1+x/m) := by
  have hp : 0 < m := by linarith
  have hb : 598/1000 + max (-(m-x)) 0 / (2*m) < log (1+x/m) := by
    rcases le_total m x with h|h
    · rw [max_eq_left (by linarith : 0 ≤ -(m-x)),neg_sub,
        show (x-m)/(2*m) = ((x-m)/m)/2 by rw [div_div, mul_comm m],
        show 1+x/m = 2+((x-m)/m) by field_simp; ring]
      exact long_log_segment (div_nonneg (by linarith) hp.le)
        ((div_le_iff₀ hp).mpr (by linarith))
    rw [max_eq_right (by linarith : -(m-x) ≤ 0),zero_div,add_zero]
    apply long_log_base
    rw [← sub_le_iff_le_add',le_div_iff₀ hp]
    linarith
  have h := mul_lt_mul_of_pos_left hb (pow_pos hp 2)
  rw [mul_add, show m^2 * (max (-(m-x)) 0 / (2*m)) = max (-(m-x)) 0*m/2 by
    field_simp; ring] at h
  linarith [mul_le_mul_of_nonneg_left hm hp.le]

end Selection
