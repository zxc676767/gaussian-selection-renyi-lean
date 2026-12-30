import SharpOuter
import Mathlib.Data.Real.Pi.Bounds

/-! Extending the exact scaled certificate to the two unbounded rays. -/
noncomputable section
open Real
namespace SharpGap

theorem exp_cut {x : ℝ} (hx : 0 ≤ x) :
    1 - exp (-x) ≤ x / (1+x/2) := by
  rcases le_total 2 x with h|h
  · rw [le_div_iff₀ (by positivity : 0 < 1+x/2)]
    linarith [mul_pos (exp_pos (-x)) (show 0 < 1+x/2 by positivity)]
  refine (sub_le_sub_left (pade_exp (-x)) 1).trans ?_
  rw [sub_div' _ _ _ (den_pos (-x)).ne', div_le_div_iff₀ (den_pos _) (by positivity)]
  unfold num den
  linarith [mul_nonneg (pow_nonneg hx 3) (show 0 ≤ 10-x by linarith)]

theorem exp_cut_shift {A C D : ℝ} (ha : 0 ≤ A) (hc : 0 ≤ C) (hd : 0 ≤ D)
    (hb : 2*C ≤ A^2) : 1 - exp (-(D*(A+C*D))) ≤ D*A := by
  apply (exp_cut (show 0 ≤ D*(A+C*D) by positivity)).trans
  rw [div_le_iff₀ (by positivity : 0 < 1+D*(A+C*D)/2)]
  linarith [mul_le_mul_of_nonneg_right hb (sq_nonneg D), show 0 ≤ A*C*D^3 by positivity]

theorem fall_extend {a b A C : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hA : 0 ≤ A) (hc : 0 ≤ C) (hb : 2*C ≤ A^2) :
    fall b (A+C*(b-a)) ≤ fall a A := by
  rcases ha.eq_or_lt with h0|hpos
  · subst a
    rcases hab.eq_or_lt with h|h
    · simp [← h]
    rw [fall, if_neg h.ne', fall, if_pos rfl, div_le_iff₀ h, sub_zero, mul_comm A b]
    exact exp_cut_shift hA hc h.le hb
  have hbp := hpos.trans_le hab
  have hm : 2*C ≤ (A+C*a)^2 :=
    hb.trans (pow_le_pow_left₀ hA (le_add_of_nonneg_right (mul_nonneg hc ha)) _)
  have hd := exp_cut_shift (by positivity : 0 ≤ A+C*a) hc (sub_nonneg.mpr hab) hm
  have hx : a*(A+C*a) ≤ exp (a*A)-1 := by
    linarith [quadratic_le_exp_of_nonneg (mul_nonneg ha hA),
      mul_le_mul_of_nonneg_left hb (sq_nonneg a)]
  have hl := mul_le_mul_of_nonneg_left hd ha
  have hr := mul_le_mul_of_nonneg_left hx (sub_nonneg.mpr hab)
  have he : b*(A+C*(b-a)) = a*A + (b-a)*(A+C*a+C*(b-a)) := by ring
  rw [fall, fall, if_neg hbp.ne', if_neg hpos.ne', div_le_div_iff₀ hbp hpos,
    he, neg_add, exp_add, exp_neg]
  apply le_of_mul_le_mul_left _ (exp_pos (a*A))
  field_simp
  linarith

end SharpGap
