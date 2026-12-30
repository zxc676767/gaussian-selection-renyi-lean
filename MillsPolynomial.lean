import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

noncomputable section
namespace Selection

def barrierB (L v : ℝ) := (1-v)*(L-v)-2*v^2*(1-2*v)
def barrierE (L v : ℝ) := 2*v^2-(1-v)*(L-v)

theorem barrierB_sign {v L : ℝ} (hv : 0 < v) (hu : v < 1) (hL : v < L)
    (hn : barrierB L v ≤ 0) : 0 < (1-v)*(2*v^2 - (L-v)*(1+L-12*v^2)) := by
  have hv' := sub_pos.mpr hu
  have hq := sub_pos.mpr hL
  have h : (1-v)*(L-v) ≤ 2*v^2*(1-2*v) := sub_nonpos.mp hn
  have hw := pos_of_mul_pos_right ((mul_pos hv' hq).trans_le h) (by positivity)
  have he : 0 < 6-15*v+8*v^2 := by nlinarith [sq_nonneg (1-2*v)]
  apply mul_pos hv'
  apply sub_pos.mpr
  rcases le_or_gt (1+L-12*v^2) 0 with hneg|hp
  · exact lt_of_le_of_lt (mul_nonpos_of_nonneg_of_nonpos hq.le hneg) (by positivity)
  have ht : (1-2*v)*(1+L-12*v^2) < 1-v := by
    apply lt_of_mul_lt_mul_left _ hv'.le
    linarith only [mul_le_mul_of_nonneg_left h hw.le, mul_pos (pow_pos hv 2) he]
  apply lt_of_mul_lt_mul_left _ hv'.le
  linarith only [mul_le_mul_of_nonneg_right h hp.le,
    mul_lt_mul_of_pos_left ht (show 0 < 2*v^2 by positivity)]

theorem barrierE_sign {v L : ℝ} (hv : 0 < v) (hu : v < 1) (hL : v < L)
    (hn : barrierE L v ≤ 0) : 0 < (1-v)*((L-v)*(1+L)-2*v^2) := by
  apply mul_pos (sub_pos.mpr hu)
  have h : 2*v^2 ≤ (1-v)*(L-v) := sub_nonpos.mp hn
  linarith [mul_pos (sub_pos.mpr hL) (add_pos (hv.trans hL) hv)]

end Selection
