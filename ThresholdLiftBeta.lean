import SharpLarge
import TriadThreshold

noncomputable section
open Real
namespace SharpGap

theorem exp_gap_increase {a b : ℝ} (ha : 0 < a) (hb : a ≤ b) (y : ℝ) :
    b*(exp (a*y)-1) ≤ a*(exp (b*y)-1) := by
  have h1 := mul_le_mul_of_nonneg_left (add_one_le_exp ((b-a)*y)) (exp_pos (a*y)).le
  have h2 := mul_le_mul_of_nonneg_left (add_one_le_exp (-(a*y))) (exp_pos (a*y)).le
  rw [← exp_add, show a*y+(b-a)*y = b*y by ring] at h1
  rw [← exp_add, add_neg_cancel, exp_zero] at h2
  linarith [mul_le_mul_of_nonneg_left h1 ha.le, mul_le_mul_of_nonneg_left h2
    (sub_nonneg.mpr hb)]

theorem rise_beta {a b d : ℝ} (ha : 0 < a) (hb : a ≤ b) (hd : 0 ≤ d) (s : ℝ) :
    b * rise d (a*s) ≤ a * rise d (b*s) := by
  rcases hd.eq_or_lt with h|h
  · rw [← h]; simp only [rise,if_true]; exact le_of_eq (by ring)
  simp only [rise, if_neg h.ne', ← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ h.le
  rw [mul_left_comm d a, mul_left_comm d b]
  exact exp_gap_increase ha hb (d*s)

theorem fall_beta {a b e : ℝ} (ha : 0 < a) (hb : a ≤ b) (he : 0 ≤ e) (t : ℝ) :
    a * fall e (b*t) ≤ b * fall e (a*t) := by
  rcases he.eq_or_lt with h|h
  · rw [← h]; simp only [fall,if_true]; exact le_of_eq (by ring)
  simp only [fall, if_neg h.ne', ← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ h.le
  rw [show -(e*(a*t)) = a*(-(e*t)) by ring, show -(e*(b*t)) = b*(-(e*t)) by ring]
  linarith [exp_gap_increase ha hb (-(e*t))]

theorem secant_beta {a b d e s t : ℝ} (ha : 0 < a) (hb : a ≤ b)
    (hd : 0 ≤ d) (he : 0 ≤ e) (h : fall e (a*t) < rise d (a*s)) :
    fall e (b*t) < rise d (b*s) := by
  apply lt_of_mul_lt_mul_left _ ha.le
  exact (fall_beta ha hb he t).trans_lt
    ((mul_lt_mul_of_pos_left h (ha.trans_le hb)).trans_le (rise_beta ha hb hd s))

end SharpGap
