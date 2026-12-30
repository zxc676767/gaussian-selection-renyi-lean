import SharpLarge

/-! A second scalar certificate uses the two distinct rank bounds.
Centred coordinates keep the polynomial proof uniform at both ties. -/
noncomputable section
open Real SharpGap
namespace Selection

def tri8P (w : ℝ) := 83/100 + 31/200*w^2
def tri8C (w : ℝ) := 393/500 - 179/1000*w

def tri8Q (z : ℝ) :=
  78386686813243138125 - 249704476628094070125*z + 472630549590772134350*z^2 +
  z^2*(1000000000000000000000
    + 152857414699786429050*z^1
    + 8800205755373598375*z^2
    + 4369980393305948625*z^3
    - 1650490455310166700*z^4
    + 14342762923467900*z^5
    - 53911345391083125*z^6
    - 1599342741202875*z^7
    - 643156979947650*z^8
    - 30665783836950*z^9
    - 1364267673375*z^10
    - 309956735625*z^11)

set_option maxHeartbeats 3200000 in
theorem tri8_second_poly (w : ℝ) :
    8192000000000000000 * margin w (tri8P w) (tri8P w+tri8C w) = tri8Q (1-2*w) := by
  unfold margin tri8P tri8C tri8Q
  ring

set_option maxHeartbeats 800000 in
theorem tri8_second_pos {z : ℝ} (hz : |z| ≤ 1) : 0 < tri8Q z := by
  have h (k : ℕ) : -1 ≤ z^k ∧ z^k ≤ 1 := by
    apply abs_le.mp
    rw [abs_pow]
    exact pow_le_one₀ (abs_nonneg _) hz
  have h0 : 0 < (78386686813243138125:ℝ) - 249704476628094070125*z + 472630549590772134350*z^2 := by
    linarith only [sq_nonneg (z-1/4),sq_nonneg z,(h 1).2]
  unfold tri8Q
  refine add_pos_of_pos_of_nonneg h0 (mul_nonneg (sq_nonneg z) ?_)
  linarith only [(h 1).1,(h 2).1,(h 3).1,(h 4).2,(h 5).1,(h 6).2,(h 7).2,(h 8).2,(h 9).2,(h 10).2,(h 11).2]

theorem tri8_second_base {w : ℝ} (hw : 0 ≤ w) (hw' : w ≤ 1) :
    fall (1-w) (tri8P w+tri8C w) < rise w (tri8P w) := by
  have hh : 0 < margin w (tri8P w) (tri8P w+tri8C w) := by
    have hz : |1-2*w| ≤ 1 := abs_le.mpr (by constructor <;> linarith)
    linarith only [tri8_second_poly w,tri8_second_pos hz]
  apply lt_of_le_of_lt (fall_bound (sub_nonneg.mpr hw') _)
  apply lt_of_lt_of_le _ (rise_bound hw _)
  rw [div_lt_div_iff₀ (den_pos _) (den_pos _)]
  have h := sub_pos.mp hh
  unfold den
  convert h using 1 <;> ring

theorem tri8_second_front {w T : ℝ} (hw : 0 ≤ w) (hw' : w ≤ 1)
    (ht : tri8P w ≤ T) : fall (1-w) (T+tri8C w) < rise w T := by
  have hb : 0 ≤ tri8P w := by unfold tri8P; positivity
  have hc : 0 ≤ tri8C w := by unfold tri8C; linarith only [hw']
  have hl := rise_increment hw hb ht
  have hr := fall_increment (sub_nonneg.mpr hw') (add_nonneg hb hc)
    (add_le_add_right ht (tri8C w))
  linarith only [hl,hr,tri8_second_base hw hw']

theorem tri8_second_back {w T : ℝ} (hw : 1 ≤ w) (hw' : w ≤ 3/2)
    (ht : tri8P w ≤ T) : T+607/1000*w < rise w T := by
  have hw0 := zero_lt_one.trans_le hw
  have hT : 197/200 ≤ T := by
    unfold tri8P at ht
    linarith only [pow_le_pow_left₀ zero_le_one hw 2,ht]
  have hT' := mul_le_mul_of_nonneg_left hT hw0.le
  have hp : (2.65:ℝ) < exp (197/200) := by
    apply lt_of_lt_of_le _ (pade_exp _)
    norm_num [num,den]
  have he := mul_le_mul_of_nonneg_left (add_one_le_exp (w*T-197/200)) (exp_pos (197/200)).le
  rw [← exp_add,show 197/200+(w*T-197/200)=w*T by ring] at he
  rw [rise,if_neg hw0.ne',lt_div_iff₀ hw0]
  linarith only [he,mul_lt_mul_of_pos_right hp (show 0 < w*T-197/200+1 by
    linarith only [hT',hw]),hT',hw,mul_nonneg (sub_nonneg.mpr hw) (sub_nonneg.mpr hw')]

theorem tri8_second_scaled {w y T : ℝ} (hw : 0 ≤ w) (hw' : w ≤ 3/2) (hy : 0 ≤ y)
    (hD : 1 ≤ w+y) (ht : tri8P w ≤ T) :
    fall y (T+607/1000*w+393/500*y) < rise w T := by
  have h0 : 83/100 ≤ T := by
    unfold tri8P at ht
    linarith only [ht,sq_nonneg w]
  have hc : 0 ≤ (393:ℝ)/500 := by norm_num
  rcases le_total w 1 with h|h
  · have ha : 1.4 ≤ T+tri8C w := by unfold tri8C;linarith only [h,h0]
    have h1 := fall_extend (sub_nonneg.mpr h) (show 1-w ≤ y by linarith only [hD])
      (show 0 ≤ T+tri8C w by linarith only [ha]) hc
      (by nlinarith only [ha,sq_nonneg (T+tri8C w-1)])
    rw [show T+607/1000*w+393/500*y=T+tri8C w+393/500*(y-(1-w)) by unfold tri8C;ring]
    exact h1.trans_lt (tri8_second_front hw h ht)
  have ha : 1.4 ≤ T+607/1000*w := by linarith only [h,h0]
  have h1 := fall_extend (a := 0) le_rfl hy
    (show 0 ≤ T+607/1000*w by linarith only [ha]) hc
    (by nlinarith only [ha,sq_nonneg (T+607/1000*w-1)])
  rw [sub_zero] at h1
  apply lt_of_le_of_lt h1
  simpa only [fall,if_true] using tri8_second_back h hw' ht

end Selection
