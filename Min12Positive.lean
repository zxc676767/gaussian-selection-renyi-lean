import Min12Chain

noncomputable section
open Set Real MeasureTheory Filter ProbabilityTheory
open scoped Topology
namespace Selection

variable {x y p q t a b c β D : ℝ}

/-- Affine pricing implies the strict ordering of logarithmic slopes.
This is the only input from the stationary equations that the sign of
the third weighted derivative needs. -/
theorem min12_log_order (hx : 0 < x) (hy : 0 < y) (hp : 0 < p)
    (ht : 0 < β) (hz : min12Signal x y p q β = 0) : y*p < x*q := by
  apply lt_of_mul_lt_mul_left _ ht.le
  unfold min12Signal at hz
  linarith only [hz,mul_lt_mul_of_pos_left (add_one_lt_exp (mul_pos ht hp).ne') hy,
    mul_le_mul_of_nonneg_left (add_one_le_exp (β*(-q))) hx.le]

theorem min12_weighted_power (hx : 0 < x) (hy : 0 < y) (ht : t < 1)
    (h : y*p < x*q) :
    x+y < y*exp (p*(t-1)/2)+x*exp (q*(1-t)/2) := by
  have hh := mul_lt_mul_of_pos_left h (sub_pos.mpr ht)
  linarith only [hh,mul_le_mul_of_nonneg_left (add_one_le_exp (p*(t-1)/2)) hy.le,
    mul_le_mul_of_nonneg_left (add_one_le_exp (q*(1-t)/2)) hx.le]

theorem min12_cauchy {r s : ℝ} (hx : 0 < x) (hy : 0 < y) (hp : 0 < p) (hq : 0 < q)
    (h : x+y < y*r+x*s) :
    (x+y)^2*p*q < y^2*r^2*p*(p+q)+x^2*s^2*q*(p+q) := by
  have hh := pow_lt_pow_left₀ h (add_pos hx hy).le (by decide : (2:ℕ) ≠ 0)
  linarith only [mul_lt_mul_of_pos_right hh (mul_pos hp hq),sq_nonneg (p*y*r-q*x*s)]

theorem min12_half_top (ha : 0 < a) (hb : 0 < b) (t : ℝ) :
    exp (log (a/b)*(t-1)/2)^2 / b = exp (t*log (a/b))/a := by
  rw [sq,←exp_add,show log (a/b)*(t-1)/2+log (a/b)*(t-1)/2 =
    t*log (a/b)-log (a/b) by ring,exp_sub,exp_log (div_pos ha hb)]
  field_simp
  ring

theorem min12_half_bottom (hb : 0 < b) (hc : 0 < c) (t : ℝ) :
    exp (log (b/c)*(1-t)/2)^2 / b = exp (t*(-log (b/c)))/c := by
  rw [sq,←exp_add,show log (b/c)*(1-t)/2+log (b/c)*(1-t)/2 =
    t*(-log (b/c))+log (b/c) by ring,exp_add,exp_log (div_pos hb hc)]
  field_simp
  ring

set_option maxHeartbeats 750000 in
theorem min12_third_pos (ha : b < a) (hb : c < b) (hc : 0 < c)
    (hx : 0 < x) (hy : 0 < y) (hD : 0 < D)
    (h : y*log (a/b) < x*log (b/c)) (ht : t < 1) :
    0 < min12Third (D*(y^2/a)) (D*(x^2/c)) (D*((x+y)^2/b)) (log (a/b)) (log (b/c)) t := by
  have hb' := hc.trans hb
  have ha' := hb'.trans ha
  have hp := log_pos ((one_lt_div hb').mpr ha)
  have hq := log_pos ((one_lt_div hc).mpr hb)
  have hh := min12_cauchy hx hy hp hq (min12_weighted_power hx hy ht h)
  have h₁ := min12_half_top ha' hb' t
  have h₂ := min12_half_bottom hb' hc t
  have h₁' := congrArg (D*y^2*log (a/b)*(log (a/b)+log (b/c))*·) h₁
  have h₂' := congrArg (D*x^2*log (b/c)*(log (a/b)+log (b/c))*·) h₂
  unfold min12Third
  linear_combination (D/b)*hh+h₁'+h₂'

end Selection
