import Min12Station

noncomputable section
open Set Real MeasureTheory Filter ProbabilityTheory
open scoped Topology
namespace Selection

variable {x y t p q a b c : ℝ}

def min12Scale (A B C U V u v t : ℝ) :=
  t * (A*u+B*v+C) - U*(u-1) - V*(1-v)

theorem min12_F_scale (hp : 0 < p) (hq : 0 < q) (ht : 0 < t)
    (A B C U V : ℝ) :
    t * min12F A B C U V p q t =
      min12Scale A B C U V (exp (t*p)) (exp (t*(-q))) t := by
  have hh (z : ℝ) (hz : z ≠ 0) : t*z*min12J (t*z) = exp (t*z)-1 :=
    mul_div_cancel₀ _ (mul_ne_zero ht.ne' hz)
  unfold min12Scale min12F min12Piece
  linear_combination -U * hh p hp.ne' + V * hh (-q) (neg_ne_zero.mpr hq.ne')

theorem min12_F_power (ha : b < a) (hb : c < b) (hc : 0 < c) (ht : 0 < t)
    (A B C U V : ℝ) :
    t * min12F A B C U V (log (a/b)) (log (b/c)) t * b^t =
      t * (A*a^t+B*c^t+C*b^t) - U*(a^t-b^t) - V*(b^t-c^t) := by
  have hb' := hc.trans hb
  have ha' := hb'.trans ha
  rw [min12_F_scale (log_pos ((one_lt_div hb').mpr ha))
    (log_pos ((one_lt_div hc).mpr hb)) ht,←log_inv,inv_div]
  have h (z : ℝ) (hz : 0 < z) : exp (t*log (z/b))*b^t = z^t := by
    rw [mul_comm t,←rpow_def_of_pos (div_pos hz hb'),div_rpow hz.le hb'.le,
      div_mul_cancel₀ _ (rpow_pos_of_pos hb' t).ne']
  unfold min12Scale
  linear_combination (t*A-U) * h a ha' + (t*B+V) * h c hc

/-- Symmetric expression using the slopes at the three nodes of the quadratic
interpolant through the t-th powers of their probabilities. -/
def min12Sym (a b c x y e f g t : ℝ) :=
  let r := (a^t-b^t)/x
  let s := (b^t-c^t)/y
  let w := (r-s)/(x+y)
  let D := min12Det e f g
  y^2*(D*t*a^(t-1)-g*(r+x*w)) +
    (x+y)^2*(D*t*b^(t-1)-e*(r-x*w)) +
    x^2*(D*t*c^(t-1)-f*(s-y*w))

set_option maxHeartbeats 950000 in
theorem min12_symmetric (ha : b < a) (hb : c < b) (hc : 0 < c)
    (hx : 0 < x) (hy : 0 < y) (ht : 0 < t) (e f g : ℝ) :
    t * min12Trial a b c x y e f g (min12U e f g x y) (min12V e f g x y) t * b^t =
      min12Sym a b c x y e f g t := by
  have hb' := hc.trans hb
  have ha' := hb'.trans ha
  dsimp only [min12Trial,min12Sym]
  rw [min12_F_power ha hb hc ht,rpow_sub_one ha'.ne',rpow_sub_one hb'.ne',rpow_sub_one hc.ne']
  have hh := min12_interpolation e f g hx hy (a^t) (b^t) (c^t)
  dsimp only at hh
  linear_combination -hh

end Selection
