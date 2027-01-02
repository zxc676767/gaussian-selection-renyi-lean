import Run18StarBoundPrice

/-! An exponential majorant for simultaneous positive gains. The
shift by one makes the scalar exponential inequality tangent. -/
noncomputable section
open Set Real MeasureTheory ProbabilityTheory
namespace Selection

variable {n : ℕ} {p : Fin n → ℝ} {i j k : Fin n} {t L : ℝ}

theorem star18_excess (ht : 0 < t) (u v : ℝ) :
    (2 * t) * min (max u 0) (max v 0) ≤ exp (t * (u+v) - 1) := by
  by_cases h : 0 < min (max u 0) (max v 0)
  · have hu : 0 < u := by
      by_contra! hn
      rw [max_eq_right hn] at h
      exact (not_le.mpr h) (min_le_left _ _)
    have hv : 0 < v := by
      by_contra! hn
      rw [max_eq_right hn] at h
      exact (not_le.mpr h) (min_le_right _ _)
    rw [max_eq_left hu.le,max_eq_left hv.le]
    have hm : 2 * min u v ≤ u + v := by
      linarith only [min_le_left u v,min_le_right u v]
    linarith only [mul_le_mul_of_nonneg_left hm ht.le,add_one_le_exp (t * (u+v) - 1)]
  exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) (le_of_not_gt h)).trans (exp_pos _).le

theorem star18_excess_price (ht : 0 < t) {c : Fin n → ℝ}
    (hi : L ≤ c j - c i) (hk : L ≤ c j - c k) (x : Fin n → ℝ) :
    (2 * t) * min (star18Gap j i c x) (star18Gap j k c x) ≤
      exp (-1 - 2*t*L) * exp (t * (x i + x k - 2 * x j)) := by
  unfold star18Gap
  apply (star18_excess ht _ _).trans
  rw [←exp_add,exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_left hi ht.le,mul_le_mul_of_nonneg_left hk ht.le]

end Selection
