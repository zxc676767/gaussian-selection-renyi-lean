import Run18ShiftPairContinuity

/-! Moving mass from the larger of a pair to the smaller. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection


variable {x y s t u a b m : ℝ}

def shiftpair18G (x y t : ℝ) := shiftpair18F (x+t)+shiftpair18F (y-t)

theorem shiftpair18_cont (x y : ℝ) : Continuous (shiftpair18G x y) :=
  (shiftpair18_continuous.comp (continuous_const.add continuous_id)).add
    (shiftpair18_continuous.comp (continuous_const.sub continuous_id))

theorem shiftpair18_diff (hp : 0 < x+t) (hq : 0 < y-t) :
    HasDerivAt (shiftpair18G x y)
      ((log (x+t)-log (y-t))*log ((x+t)*(y-t))) t := by
  have hh := (shiftpair18_deriv hp).comp t ((hasDerivAt_id' t).const_add x)
  have hl := (shiftpair18_deriv hq).comp t ((hasDerivAt_id' t).const_sub y)
  convert hh.add hl using 1
  rw [log_mul hp.ne' hq.ne']
  ring

theorem shiftpair18_up (hp : 0 < x+t) (hq : x+t < y-t)
    (h : (x+t)*(y-t) < 1) : 0 < deriv (shiftpair18G x y) t := by
  rw [(shiftpair18_diff hp (hp.trans hq)).deriv]
  exact mul_pos_of_neg_of_neg (sub_neg.mpr (log_lt_log hp hq))
    (log_neg (mul_pos hp (hp.trans hq)) h)

theorem shiftpair18_down (hp : 0 < x+t) (hq : x+t < y-t)
    (h : 1 < (x+t)*(y-t)) : deriv (shiftpair18G x y) t < 0 := by
  rw [(shiftpair18_diff hp (hp.trans hq)).deriv]
  exact mul_neg_of_neg_of_pos (sub_neg.mpr (log_lt_log hp hq)) (log_pos h)

end Selection
