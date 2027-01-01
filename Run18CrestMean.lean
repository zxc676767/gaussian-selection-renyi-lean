import Run18RaceKernel

/-! The two-point geometric mean inequality with the slack exhibited
as a square. Zero coordinates are allowed. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {a b d e u v : ℝ}

theorem crest18_square (ha : 0 ≤ a) (hb : 0 ≤ b) (hd : 0 ≤ d) (he : 0 ≤ e)
    (hu : 0 ≤ u) (hv : 0 ≤ v) :
    (√(a*d+b*e)*√(a*u+b*v))^2 =
      (a*(√d*√u)+b*(√e*√v))^2 + a*b*(√d*√v-√e*√u)^2 := by
  rw [mul_pow,sq_sqrt (by positivity),sq_sqrt (by positivity)]
  conv_lhs =>
    rw [←sq_sqrt hd,←sq_sqrt he,←sq_sqrt hu,←sq_sqrt hv]
  ring

theorem crest18_mean (ha : 0 < a) (hb : 0 < b) (hd : 0 ≤ d) (he : 0 ≤ e)
    (hu : 0 ≤ u) (hv : 0 ≤ v) :
    a*(√d*√u)+b*(√e*√v) ≤ √(a*d+b*e)*√(a*u+b*v) := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [crest18_square ha.le hb.le hd he hu hv]
  exact le_add_of_nonneg_right (by positivity)

theorem crest18_strict (ha : 0 < a) (hb : 0 < b) (hd : 0 ≤ d) (he : 0 ≤ e)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hs : d+u = e+v) (hne : d ≠ e) :
    a*(√d*√u)+b*(√e*√v) < √(a*d+b*e)*√(a*u+b*v) := by
  have hh : 0 < d+u := by
    by_contra! h
    exact hne (by linarith only [hd,he,hu,hv,h,hs])
  have hx : √d*√v-√e*√u ≠ 0 := by
    intro h
    have hl := congrArg (fun w : ℝ => w^2) (sub_eq_zero.mp h)
    dsimp only at hl
    rw [mul_pow,mul_pow,sq_sqrt hd,sq_sqrt hv,sq_sqrt he,sq_sqrt hu] at hl
    apply hne
    apply mul_right_cancel₀ hh.ne'
    linarith only [hl,congrArg (fun w => d*w) hs]
  apply lt_of_pow_lt_pow_left₀ 2 (by positivity)
  rw [crest18_square ha.le hb.le hd he hu hv]
  exact lt_add_of_pos_right _ (mul_pos (mul_pos ha hb) (sq_pos_of_ne_zero hx))

end Selection
