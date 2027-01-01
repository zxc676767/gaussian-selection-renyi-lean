import Min12Restriction

noncomputable section
open Set Real MeasureTheory Filter ProbabilityTheory
open scoped Topology
namespace Selection

variable {a b c x y d r s t : ℝ} {m n : ℕ}

theorem min12_power_exact (ha : 0 < a) (hb : 0 < b) (hn : 0 < n)
    (he : d = (m:ℝ)/n) :
    exp (d*log (a/b))^n*b^m = a^m := by
  have hn' : (n:ℝ) ≠ 0 := by positivity
  rw [← exp_nat_mul,← mul_assoc,he,mul_div_cancel₀ _ hn',exp_nat_mul,
    exp_log (div_pos ha hb),div_pow,div_mul_cancel₀ _ (pow_ne_zero _ hb.ne')]

theorem min12_power_move (hb : 0 < b) (hs : 0 ≤ s) (hn : 0 < n)
    (he : r^n*b^m ≤ s^n*b^m) : r ≤ s :=
  le_of_pow_le_pow_left₀ hn.ne' hs
    (le_of_mul_le_mul_right he (pow_pos hb _))

def min12Polynomial (a b c x y e f g r : ℝ) (m n : ℕ) :=
  (n:ℝ)*(r-1)*min12Numer e f g x y*(a*b*c) -
  (m:ℝ)*(x*r*y^2*b*c+x*(x+y)^2*a*c+(x-y*(r-1))*x^2*a*b)*min12Det e f g

def min12Lower (a b c x y e f g r d : ℝ) :=
  min12Numer e f g x y -
    (d*x/(r-1)*min12Cost a b c x y+d*min12Tilt a c x y)*min12Det e f g

set_option maxHeartbeats 500000 in
theorem min12_polynomial_eq {e f g : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hr : 1 < r) (hn : 0 < n) (he : d = (m:ℝ)/n) :
    min12Polynomial a b c x y e f g r m n =
      (n:ℝ)*(r-1)*(a*b*c)*min12Lower a b c x y e f g r d := by
  have h1 : 0 < r-1 := sub_pos.mpr hr
  have h2 : 0 < (n:ℝ) := by positivity
  unfold min12Polynomial min12Lower min12Cost min12Tilt
  rw [he]
  field_simp
  ring

theorem min12_polynomial_pos {e f g : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hr : 1 < r) (hn : 0 < n) (he : d = (m:ℝ)/n) :
    0 < min12Polynomial a b c x y e f g r m n ↔ 0 < min12Lower a b c x y e f g r d := by
  rw [min12_polynomial_eq ha hb hc hr hn he]
  exact mul_pos_iff_of_pos_left (mul_pos (mul_pos (by positivity) (sub_pos.mpr hr)) (by positivity))

theorem min12_lower_mono {e f g : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hx : 0 < x) (hy : 0 < y) (he : 0 < e) (hf : 0 < f) (hg : 0 < g)
    (hd : 0 < d) (hr : 1 < r) (hu : r ≤ s) :
    min12Lower a b c x y e f g r d ≤ min12Lower a b c x y e f g s d := by
  apply sub_le_sub_left
  apply mul_le_mul_of_nonneg_right _ (min12_det_pos he hf hg).le
  refine add_le_add ?_ le_rfl
  apply mul_le_mul_of_nonneg_right _ (min12_cost_pos ha hb hc hx hy).le
  exact div_le_div_of_nonneg_left (mul_pos hd hx).le (sub_pos.mpr hr) (show r-1 ≤ s-1 by linarith only [hu])

end Selection
