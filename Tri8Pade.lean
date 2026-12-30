import SharpLarge

/-! Rational scalar certificate at diameter 18/5. The numerator
after two Padé estimates is a positive quadratic and five
nonnegative pairs of successive powers of 1-w. -/
noncomputable section
open Real SharpGap
namespace Selection

def tri8T (w : ℝ) := 14/15 + 11/50*w^2

def tri8Pairs (z : ℝ) :=
  (2398971600000 - 14956275341700*z + 32016410798850*z^2) +
  z^3 * (28466243295300 - 14326314750450*z) +
  z^5 * (11007520147800 - 5254005705300*z) +
  z^7 * (2170829370600 - 804469020300*z) +
  z^9 * (203730446700 - 45393821550*z) +
  z^11 * (5336644500 - 533664450*z)

set_option maxHeartbeats 2000000 in
theorem tri8_poly (w : ℝ) :
    75937500000 * margin w (tri8T w) (tri8T w+1) = tri8Pairs (1-w) := by
  unfold margin tri8T tri8Pairs
  ring

theorem tri8_poly_pos {z : ℝ} (hz : 0 ≤ z) (hu : z ≤ 1) : 0 < tri8Pairs z := by
  have h0 : 0 < (2398971600000:ℝ) - 14956275341700*z + 32016410798850*z^2 := by
    linarith only [sq_nonneg (z-1/4),hz,sq_nonneg z]
  have h3 : 0 < (28466243295300:ℝ) - 14326314750450*z := by linarith only [hu]
  have h5 : 0 < (11007520147800:ℝ) - 5254005705300*z := by linarith only [hu]
  have h7 : 0 < (2170829370600:ℝ) - 804469020300*z := by linarith only [hu]
  have h9 : 0 < (203730446700:ℝ) - 45393821550*z := by linarith only [hu]
  have h11 : 0 < (5336644500:ℝ) - 533664450*z := by linarith only [hu]
  unfold tri8Pairs
  positivity

theorem tri8_scaled_base {w : ℝ} (hw : 0 ≤ w) (hw' : w ≤ 1) :
    fall (1-w) (tri8T w+1) < rise w (tri8T w) := by
  have hh : 0 < margin w (tri8T w) (tri8T w+1) := by
    linarith only [tri8_poly w,tri8_poly_pos (sub_nonneg.mpr hw') (sub_le_self 1 hw)]
  apply lt_of_le_of_lt (fall_bound (sub_nonneg.mpr hw') _)
  apply lt_of_lt_of_le _ (rise_bound hw _)
  rw [div_lt_div_iff₀ (den_pos _) (den_pos _)]
  have h := sub_pos.mp hh
  unfold den
  convert h using 1 <;> ring

theorem tri8_scaled_front {w T : ℝ} (hw : 0 ≤ w) (hw' : w ≤ 1)
    (ht : tri8T w ≤ T) : fall (1-w) (T+1) < rise w T := by
  have hb : 0 ≤ tri8T w := by unfold tri8T; positivity
  have hl := rise_increment hw hb ht
  have hr := fall_increment (sub_nonneg.mpr hw') (show 0 ≤ tri8T w+1 by positivity)
    (add_le_add_right ht 1)
  linarith only [hl,hr,tri8_scaled_base hw hw']

theorem tri8_scaled_back {w T : ℝ} (hw : 1 ≤ w) (hw' : w ≤ 5/4)
    (ht : tri8T w ≤ T) : T+w < rise w T := by
  have hw0 := zero_lt_one.trans_le hw
  have hT : 173/150 ≤ T := by
    unfold tri8T at ht
    linarith only [pow_le_pow_left₀ zero_le_one hw 2,ht]
  have hT' := mul_le_mul_of_nonneg_left hT hw0.le
  have hp : (3.16:ℝ) < exp (173/150) := by
    apply lt_of_lt_of_le _ (pade_exp _)
    norm_num [num,den]
  have he := mul_le_mul_of_nonneg_left (add_one_le_exp (w*T-173/150)) (exp_pos (173/150)).le
  rw [← exp_add,show 173/150+(w*T-173/150)=w*T by ring] at he
  rw [rise,if_neg hw0.ne',lt_div_iff₀ hw0]
  linarith only [he,mul_lt_mul_of_pos_right hp (show 0 < w*T-173/150+1 by
    linarith only [hT',hw]),hT',hw,mul_nonneg (sub_nonneg.mpr hw) (sub_nonneg.mpr hw')]

theorem tri8_scaled {w y T : ℝ} (hw : 0 ≤ w) (hw' : w ≤ 5/4) (hy : 0 ≤ y)
    (hD : 1 ≤ w+y) (ht : tri8T w ≤ T) :
    fall y (T+(w+y)) < rise w T := by
  have h0 : 14/15 ≤ T := by
    unfold tri8T at ht
    linarith only [ht,sq_nonneg w]
  rcases le_total w 1 with h|h
  · have h1 := fall_extend (sub_nonneg.mpr h) (show 1-w ≤ y by linarith only [hD])
      (show 0 ≤ T+1 by linarith only [h0]) zero_le_one
      (by nlinarith only [h0,sq_nonneg (T-1)])
    rw [show T+(w+y)=T+1+1*(y-(1-w)) by ring]
    exact h1.trans_lt (tri8_scaled_front hw h ht)
  have h1 := fall_extend (a := 0) le_rfl hy
    (show 0 ≤ T+w by linarith only [h0,h]) zero_le_one
    (by nlinarith only [h0,h,sq_nonneg (T+w-2)])
  rw [show T+(w+y)=T+w+1*(y-0) by ring]
  apply lt_of_le_of_lt h1
  simpa only [fall,if_true] using tri8_scaled_back h hw' ht

end Selection
