import Wr9Base
import Wr9Squared
import Wr9Fields

noncomputable section
open Real Set
namespace Selection

theorem wr9_tiny_lead {v : ℝ} (hv : 0 < v) (hu : 1000*v < 400) :
    wr9 v wr9P12 < 0 := by
  have h := wr9_test wr9_quad v (by push_cast;linarith) (by push_cast;linarith)
  rw [wr9_scale,Int.cast_neg,Int.cast_one,neg_one_mul] at h
  exact neg_pos.mp h

theorem wr9_large_lead {v : ℝ} (hv : 400 ≤ 1000*v) (hu : v < 1) :
    0 < wr9 v wr9P21 := by
  rcases lt_or_ge (1000*v) 700 with h|h
  · exact wr9_test wr9_lead0 v (by push_cast;linarith) (by push_cast;linarith)
  rcases lt_or_ge (1000*v) 850 with k|k
  · exact wr9_test wr9_lead1 v (by push_cast;linarith) (by push_cast;linarith)
  exact wr9_test wr9_lead2 v (by push_cast;linarith) (by push_cast;linarith)

theorem wr9_floor {v : ℝ} (hv : 0 < v) (hu : v < 1) :
    0 < wr9 v wr9P20 + wr9 v wr9P21*v := by
  have hp : 0 < wr9 v wr9Base := by
    rcases lt_or_ge (1000*v) 500 with h|h
    · exact wr9_test wr9_base0 v (by push_cast;linarith) (by push_cast;linarith)
    rcases lt_or_ge (1000*v) 750 with k|k
    · exact wr9_test wr9_base1 v (by push_cast;linarith) (by push_cast;linarith)
    rcases lt_or_ge (1000*v) 875 with a|a
    · exact wr9_test wr9_base2 v (by push_cast;linarith) (by push_cast;linarith)
    exact wr9_test wr9_base3 v (by push_cast;linarith) (by push_cast;linarith)
  have h := wr9_check wr9_base_id v
  rw [wr9_add,wr9_mul,wr9_mul,wr9_x,show wr9 v [0,0,1] = v^2 by simp [wr9,sq]] at h
  rw [h]
  exact mul_pos hp (sq_pos_of_pos hv)

theorem wr9_nonnegative_lead (x : ℝ) (h : 0 ≤ wr9 (millsV x) wr9P21) :
    0 < wr9F2 x := by
  have hh := wr9_floor (millsV_pos x) (millsV_lt_one x)
  have he := mul_nonneg h (millsQ_pos x).le
  unfold millsQ at he
  unfold wr9F2
  linarith only [he,hh]

theorem wr9_large (x : ℝ) (h : 400 ≤ 1000*millsV x) : 0 < wr9F2 x :=
  wr9_nonnegative_lead x (wr9_large_lead h (millsV_lt_one x)).le

theorem wr9_bnonzero (x : ℝ) (hz : wr9F2 x = 0) : 0 < wr9a2 x := by
  have hh : wr9 (millsV x) wr9P21 < 0 :=
    lt_of_not_ge fun he => (wr9_nonnegative_lead x he).ne' hz
  rw [wr9a2,wr9_square_2]
  exact mul_pos (sq_pos_of_ne_zero hh.ne) (millsL_pos x)

theorem wr9_qnonzero (x : ℝ) (hz : wr9F1 x = 0) : 0 < wr9a1 x := by
  by_cases hh : 1000*millsV x < 400
  · rw [wr9a1,wr9_square_1]
    exact mul_pos (sq_pos_of_ne_zero (wr9_tiny_lead (millsV_pos x) hh).ne) (millsL_pos x)
  have he := wr9_eq_1 x
  have hc : 0 < wr9c1 x := by
    have hp := millsV_pos x
    norm_num [wr9c1,wr9C1,wr9]
    positivity
  have h0 : 0 ≤ wr9a1 x := by rw [wr9a1,wr9_square_1];exact mul_nonneg (sq_nonneg _) (millsL_pos x).le
  refine lt_of_le_of_ne h0 ?_
  intro hh'
  rw [← hh',zero_mul,hz,mul_zero,zero_add] at he
  exact (mul_pos hc (wr9_large x (le_of_not_gt hh))).ne he

theorem wr9_cubic_lead (x : ℝ) : 0 < wr9a0 x := by
  have h : wr9 (millsV x) wr9P03 < 0 := by
    have h0 : 0 < 8*(millsV x)^2-15*millsV x+8 := by
      linarith only [sq_nonneg (16*millsV x-15)]
    have ht := mul_pos (sub_pos.mpr (millsV_lt_one x)) h0
    norm_num [wr9P03,wr9]
    linarith only [ht]
  rw [wr9a0,wr9_square_0]
  exact mul_pos (sq_pos_of_ne_zero h.ne) (millsL_pos x)

end Selection
