import Full10Closed
import Rank8Scalar

noncomputable section
open Set Real MeasureTheory ProbabilityTheory Filter
open scoped Topology
namespace Selection

variable {q y z : ℝ}

theorem tail11_grow (hz : 1.15 ≤ z) :
    (1.875+0.7*(z-1.15))*z ≤ exp z-1 := by
  have h1 : (3.157:ℝ) ≤ exp 1.15 := by
    have he := mul_le_mul exp_one_gt_d9.le (SharpGap.pade_exp 0.15)
      (show 0 ≤ SharpGap.num 0.15/SharpGap.den 0.15 by norm_num [SharpGap.num,SharpGap.den])
      (exp_pos _).le
    rw [←exp_add,show (1:ℝ)+0.15 = 1.15 by norm_num] at he
    exact le_trans (by norm_num [SharpGap.num,SharpGap.den]) he
  have h2 : 1+(z-1.15)+(z-1.15)^2/2 ≤ exp (z-1.15) := by
    rcases hz.eq_or_lt with rfl|h
    · norm_num
    exact (rank_exp_quadratic (sub_pos.mpr h)).le
  have hh := mul_le_mul h1 h2 (by linarith only [hz,sq_nonneg (z-1.15)]) (exp_pos _).le
  rw [←exp_add,show 1.15+(z-1.15) = z by ring] at hh
  linarith only [hh,hz,sq_nonneg (z-1.15)]

theorem tail11_sq (hq : 9 ≤ q) (hy : 0 < y) (hy' : 3.5*y ≤ q+7.03)
    (hz : 1.15 ≤ z) (hzq : 0.1*q ≤ z) :
    1.03*(q+y^2/3) ≤ (1.875+0.7*(z-1.15))*q := by
  have hh := pow_le_pow_left₀ (by positivity) hy' 2
  have h : 0 < q := by linarith only [hq]
  rcases le_total q 11.5 with he|he
  · linarith only [hh,mul_nonneg (sub_nonneg.mpr hq) (sub_nonneg.mpr he),
      mul_le_mul_of_nonneg_right hz h.le,hq,he]
  · linarith only [hh,
      mul_le_mul_of_nonneg_right hzq h.le,he,sq_nonneg (q-11.5)]

end Selection
