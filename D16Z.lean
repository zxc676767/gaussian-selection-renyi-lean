import Min12Interpolation
import Min12Pair

noncomputable section
open Real Set
namespace Selection

/-- Numerator of the diagonal interpolation test. A, B, C are the three
positive derivatives of J, in decreasing order of the associated masses.
There is no inverse Hessian in this definition. -/
def d16Z (a b c A B C x y t : ℝ) :=
  let r := (a^t-b^t)/x
  let s := (b^t-c^t)/y
  let w := (r-s)/(x+y)
  B*C*y^2*(r+x*w-t*a^(t-1)*A) +
    A*C*(x+y)^2*(r-x*w-t*b^(t-1)*B) +
    A*B*x^2*(s-y*w-t*c^(t-1)*C)

variable {a b c A B C x y t r s T : ℝ}

set_option maxHeartbeats 1100000 in
theorem d16_transform (ha : b < a) (hb : c < b) (hc : 0 < c)
    (hx : 0 < x) (hy : 0 < y) (ht : 0 < t) (A B C : ℝ) :
    t * min12EP a b c x y (A*B*C) (min12U (A*C) (A*B) (B*C) x y)
      (min12V (A*C) (A*B) (B*C) x y) t * b^t = -d16Z a b c A B C x y t := by
  have hb' := hc.trans hb
  have ha' := hb'.trans ha
  dsimp only [min12EP,d16Z]
  rw [min12_F_power ha hb hc ht,rpow_sub_one ha'.ne',rpow_sub_one hb'.ne',rpow_sub_one hc.ne']
  have hh := min12_interpolation (A*C) (A*B) (B*C) hx hy (a^t) (b^t) (c^t)
  dsimp only at hh
  linear_combination -hh

theorem d16_sign (ha : b < a) (hb : c < b) (hc : 0 < c)
    (hx : 0 < x) (hy : 0 < y) (ht : 0 < t) (A B C : ℝ) :
    0 < d16Z a b c A B C x y t ↔
      min12EP a b c x y (A*B*C) (min12U (A*C) (A*B) (B*C) x y)
        (min12V (A*C) (A*B) (B*C) x y) t < 0 := by
  rw [← neg_neg (d16Z _ _ _ _ _ _ _ _ _),←d16_transform ha hb hc hx hy ht,neg_pos]
  have hB := rpow_pos_of_pos (hc.trans hb) t
  exact ⟨fun h => neg_of_mul_neg_right (neg_of_mul_neg_left h hB.le) ht.le,
    fun h => mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg ht h) hB⟩

/-- Endpoint principle for the diagonal test with arbitrary positive
weights. In particular it applies before inserting the Gaussian integrals. -/
theorem d16_interval (ha : b < a) (hb : c < b) (hc : 0 < c)
    (hA : 0 < A) (hB : 0 < B) (hC : 0 < C)
    (hx : 0 < x) (hy : 0 < y) (hl : y*log (a/b) < x*log (b/c))
    (hr : 0 < r) (hs : s ≤ 1) (ht : t ∈ Icc r s)
    (h1 : 0 < d16Z a b c A B C x y r) (h2 : 0 < d16Z a b c A B C x y s) :
    0 < d16Z a b c A B C x y t := by
  rcases ht.1.eq_or_lt with e|e
  · rwa [← e]
  rcases ht.2.eq_or_lt with f|f
  · rwa [f]
  have ht' := hr.trans e
  apply (d16_sign ha hb hc hx hy ht' A B C).mpr
  exact min12_pair ha hb hc hx hy (mul_pos (mul_pos hA hB) hC) hl hr hs
    ((d16_sign ha hb hc hx hy hr A B C).mp h1)
    ((d16_sign ha hb hc hx hy (ht'.trans f) A B C).mp h2) ⟨e,f⟩

end Selection