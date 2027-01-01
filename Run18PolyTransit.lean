import Run18PolyFifth

/-! The loss on replacing the middle slope by an upper bound
is quadratic in its excess over the first secant rate. -/
noncomputable section
open SharpGap
namespace Selection

variable {S U T c d e v : ℝ}

theorem poly18_displacement (hd : 0 ≤ d) (he : 0 ≤ e) (hc : 0 < c)
    (hl : rise d c ≤ fall e v) (hu : S ≤ U+d/2) (ht : S ≤ T) (hU : U ≤ T) :
    S+e < U + 1/c + c*(T-U)^2/3 := by
  let q := max 0 (S-U)
  have hq : 0 ≤ q := le_max_left _ _
  have h1 : q ≤ d/2 := max_le (by positivity) (by linarith only [hu])
  have h2 : q ≤ T-U := max_le (sub_nonneg.mpr hU) (by linarith only [ht])
  have hz := poly18_mono (mul_nonneg hc.le hq)
    (show c*q ≤ d*c/2 by linarith only [mul_le_mul_of_nonneg_left h1 hc.le])
  have hm := (mul_le_mul_of_nonneg_left hz hc.le).trans ((poly18_rise hd hc).trans hl)
  have hn : e*c*poly18A (c*q) < 1 := by
    rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_left hm he).trans_lt (poly18_fall he)
  have hp : 0 < poly18A (c*q) := by unfold poly18A; positivity
  have hr := lt_of_mul_lt_mul_right (hn.trans_le poly18_quadratic) hp.le
  apply lt_of_mul_lt_mul_right _ hc.le
  rw [add_mul,add_mul,add_mul,div_mul_cancel₀ _ hc.ne']
  linarith only [hr,mul_le_mul_of_nonneg_right
    (show S-U ≤ q from le_max_right _ _) hc.le,
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hq h2 2) (sq_nonneg c)]

end Selection
