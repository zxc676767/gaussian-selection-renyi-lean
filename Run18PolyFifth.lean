import Run18Large

/-! A fifth-order lower estimate for the rising secant. -/
noncomputable section
open Real SharpGap
namespace Selection

def poly18A (z : ℝ) := 1+z+2*z^2/3+z^3/3+2*z^4/15

variable {z w c d e v : ℝ}

theorem poly18_mono (hz : 0 ≤ z) (hw : z ≤ w) : poly18A z ≤ poly18A w := by
  unfold poly18A
  linarith only [hw,pow_le_pow_left₀ hz hw 2,pow_le_pow_left₀ hz hw 3,
    pow_le_pow_left₀ hz hw 4]

theorem poly18_exp (hz : 0 ≤ z) : z*poly18A (z/2) ≤ exp z-1 := by
  have hh := sum_le_exp_of_nonneg hz 6
  norm_num [Finset.sum_range_succ,Nat.factorial] at hh
  unfold poly18A
  linarith only [hh]

theorem poly18_rise (hd : 0 ≤ d) (hc : 0 < c) :
    c*poly18A (d*c/2) ≤ rise d c := by
  rcases hd.eq_or_lt with h|h
  · rw [←h,rise,if_pos rfl]
    simp [poly18A]
  rw [rise,if_neg h.ne',le_div_iff₀ h]
  linarith only [poly18_exp (mul_nonneg hd hc.le)]

theorem poly18_fall (he : 0 ≤ e) : e*fall e v < 1 := by
  rcases he.eq_or_lt with h|h
  · rw [←h,zero_mul]
    exact one_pos
  rw [fall,if_neg h.ne',mul_div_cancel₀ _ h.ne']
  linarith only [exp_pos (-(e*v))]

theorem poly18_quadratic : 1 ≤ (1-z+z^2/3)*poly18A z := by
  unfold poly18A
  linarith only [mul_nonneg (show 0 ≤ z^4 by positivity)
    (show 0 ≤ 1-z+2*z^2 by linarith only [sq_nonneg (1-z),sq_nonneg z])]

end Selection
