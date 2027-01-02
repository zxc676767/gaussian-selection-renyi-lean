import Run18SplitGainBase

/-! Both the total mass and the objective difference turn at the
same point on the nonconstant branch. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection


variable {c t u x y m : ℝ}

theorem splitgain18_inv (ht : 0 < t) : HasDerivAt (fun x : ℝ => 1/x) (-(1/t^2)) t := by
  simpa only [one_div] using hasDerivAt_inv ht.ne'

theorem splitgain18_mass (ht : 0 < t) (c : ℝ) :
    HasDerivAt (splitgain18M c) (1-c/t^2) t := by
  convert (hasDerivAt_id' t).add ((splitgain18_inv ht).const_mul c) using 1
  ring

theorem splitgain18_diff (hc : 1 ≤ c) (ht : 0 < t) :
    HasDerivAt (splitgain18D c)
      ((1-c/t^2)*(log t^2-log (splitgain18A c t)^2)) t := by
  have hp := zero_lt_one.trans_le hc
  have ha : 0 < splitgain18A c t := by unfold splitgain18A splitgain18M; positivity
  have hh := ((shiftpair18_deriv (one_div_pos.mpr ht)).comp t (splitgain18_inv ht)).const_mul c
  have hl : HasDerivAt (splitgain18A c) ((1-c/t^2)/(c+1)) t :=
    (splitgain18_mass ht c).div_const _
  have hq := ((shiftpair18_deriv ha).comp t hl).const_mul (c+1)
  convert ((shiftpair18_deriv ht).add hh).sub hq using 1
  rw [one_div,log_inv]
  field_simp [show c+1 ≠ 0 by positivity]
  ring

end Selection
