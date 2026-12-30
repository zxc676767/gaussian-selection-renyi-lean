import Profiles

namespace Profiles

theorem chordIdentity (r p c : ℝ) :
    1+c*r*p+(c*r*p)^2/2+r^2*(1-c*p) =
      (1+r)^2/2+(1-r+c*r*p)^2/2 := by ring

theorem chordStrict (r p c s U V : ℝ) (hr : 0 < r) (hp : 0 < p)
    (hc : 0 < c) (hs : r*p < s)
    (hu : 1+c*s+c^2*s^2/2 ≤ U) (hv : 1-c*p ≤ V) :
    (1+r)^2/2 < U+r^2*V := by
  have e := mul_lt_mul_of_pos_left hs hc
  have w : c*r*p < c*s := by linarith
  have j := mul_pos (sub_pos.mpr w) (show 0 < c*s+c*r*p by
    have : 0 < s := (mul_pos hr hp).trans hs
    positivity)
  have d := chordIdentity r p c
  nlinarith [sq_nonneg (1-r+c*r*p),mul_le_mul_of_nonneg_left hv (sq_nonneg r)]

theorem impossibleChord (r d m U V : ℝ) (hd : 0 < d) (hm : 2 ≤ m)
    (hc : (1+r)^2/2 < U+r^2*V) :
    (1+r)^2*d/m < d*U+r^2*(d*V) := by
  have a := mul_le_mul_of_nonneg_right hm (show 0 ≤ (1+r)^2*d by positivity)
  have b := mul_lt_mul_of_pos_right hc hd
  rw [div_lt_iff₀ (by linarith : 0 < m)]
  nlinarith [mul_lt_mul_of_pos_right b (by linarith : 0 < m)]

theorem triangularRatio (q d A P : ℝ) (hp : 0 < P)
    (h : d^2/(2*P) ≤ (1+11*q)*A^2/(2*P)) :
    d^2 ≤ (1+11*q)*A^2 :=
  (div_le_div_iff_of_pos_right (by positivity : 0 < 2*P)).mp h

theorem pullbackSlope (P d b q z : ℝ) (hd : 0 < d) (hb : 0 < b) (hq : 0 ≤ q)
    (h : P ≤ z + 0.18*b*q*d) (k : 0.0165*b*d ≤ z) :
    P ≤ (1+11*q)*z := by
  nlinarith [mul_le_mul_of_nonneg_left k hq,show 0 ≤ b*q*d by positivity]
theorem threeCancellation (x y p d : ℝ) (hx : 0 < x) (hy : 0 ≤ y)
    (hp : 0 ≤ p) (hpx : p ≤ 1.55*x) (hd : d ≤ 1.3*x) :
    (1+2*(y/x)+(y/x)^2*p)*d ≤ 1.3*(x+2*y+1.55*y^2) := by
  apply (mul_le_mul_of_nonneg_left hd (show 0 ≤ 1+2*(y/x)+(y/x)^2*p by positivity)).trans
  calc
    _ ≤ (1+2*(y/x)+(y/x)^2*(1.55*x))*(1.3*x) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      linarith [mul_le_mul_of_nonneg_left hpx (sq_nonneg (y/x))]
    _ = _ := by field_simp; ring

theorem endDefect (r p d z A B : ℝ) (h : (1-p)*d ≤ B)
    (e : (1+2*r+r^2*p)*d < z) (g : z ≤ A) :
    (1+r)^2*d < A+r^2*B := by
  nlinarith [mul_le_mul_of_nonneg_left h (sq_nonneg r)]

theorem secantResidual (a b c : ℝ) :
    (a^2+a*b+b^2)-(b^2+b*c+c^2) = (a-c)*(a+b+c) := by ring

theorem secantTest (a b c k : ℝ) (h : c ≤ a) (s : a+b+c ≤ 0) (hk : 0 ≤ k) :
    1-k*(b^2+b*c+c^2) ≤ 1-k*(a^2+a*b+b^2) := by
  have p := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr h) s
  rw [← secantResidual] at p
  linarith [mul_nonpos_of_nonneg_of_nonpos hk p]

end Profiles
