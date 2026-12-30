import Profiles

namespace Profiles

theorem fisherDefect (N d : ℝ) (hN : 2 ≤ N) (hd : d < 1) :
    d-d^2/N < 1-1/N := by
  have h1 : 0 < N := by linarith
  have h2 : 0 < (1-d)*(N-1-d) :=
    mul_pos (by linarith) (by linarith)
  field_simp
  rw [div_lt_div_iff_of_pos_right h1]
  nlinarith

theorem curvatureCap (N d v c : ℝ) (hN : 2 ≤ N) (hd : d < 1)
    (hc : c = d-v) (hv : d^2 ≤ N*v) : c < 1-1/N := by
  have h1 : d^2/N ≤ v := (div_le_iff₀ (by linarith : 0 < N)).mpr
    (by nlinarith)
  linarith [fisherDefect N d hN hd]

theorem momentSquare (m A Q : ℝ) (hm : 0 < m) :
    (m+A)*Q-2*Q^2/m ≤ m*(m+A)^2/8 := by
  field_simp
  rw [div_le_iff₀ hm]
  nlinarith [sq_nonneg (m*(m+A)-4*Q)]

theorem upperChordIdentity (p h m A : ℝ) :
    ((h+A)^2+p*(p+h+2*A))*m-p*h*(p+h+2*A)-m*(m+A)^2 =
      (m-p)*(h-m)*(p+h+m+2*A) := by ring

theorem cubicBound (m p h A Q R : ℝ) (hp : 0 < p) (ha : 0 ≤ A)
    (h1 : p ≤ m) (h2 : m ≤ h)
    (hk : R-A*Q+((h+A)^2+p*(p+h+2*A))*m/8-p*h*(p+h+2*A)/8 < 0) :
    R+m*Q-2*Q^2/m < 0 := by
  have r := mul_nonneg (mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr h2))
    (show (0:ℝ) ≤ p+h+m+2*A by linarith)
  rw [← upperChordIdentity] at r
  linarith [momentSquare m A Q (by linarith)]

theorem translationPoint (f r : ℝ)
    (h : (0 ≤ f ∧ 1 ≤ r) ∨ (f ≤ 0 ∧ r ≤ 1)) : f ≤ f*r := by
  rcases h with ⟨h1,h2⟩ | ⟨h1,h2⟩
  · nlinarith
  · nlinarith

theorem endIntegrals (f g h b c : ℝ) (hb : 0 < b) (hc : 0 < c)
    (hg : g < 0) (hh : h < 0) (hf : f ≤ b*g+c*h) : f < 0 :=
  lt_of_le_of_lt hf (add_neg (mul_neg_of_pos_of_neg hb hg) (mul_neg_of_pos_of_neg hc hh))

theorem gapThreshold (q r L C : ℝ) (hp : 0 < q)
    (h1 : 2*r < L*q) (h2 : r*L ≤ C*q) :
    r*(2+L*q) < L*q+C*q^2 := by
  have := mul_le_mul_of_nonneg_right h2 hp.le
  nlinarith

theorem integerCeiling (p q i : ℕ) (h : p < i*q) (k : i*q-p < q) :
    (i-1)*q < p ∧ p ≤ i*q := by
  have h1 : i ≠ 0 := by intro he; simp [he] at h
  have h2 : i*q = (i-1)*q+q := by
    conv => lhs; lhs; rw [show i = i-1+1 by omega]
    ring
  omega
end Profiles
