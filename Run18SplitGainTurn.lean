import Run18SplitGainDerivative

/-! The difference decreases on the smaller root and increases
strictly on the larger root. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection


variable {c t u x y m : ℝ}

theorem splitgain18_sqrt (hc : 1 ≤ c) : 1 ≤ √c := by
  simpa only [sqrt_one] using sqrt_le_sqrt hc

theorem splitgain18_cont (hc : 1 ≤ c) :
    ContinuousOn (splitgain18D c) (Ici 1) := by
  intro t ht
  exact (splitgain18_diff hc (zero_lt_one.trans_le ht)).continuousAt.continuousWithinAt

theorem splitgain18_fall (hc : 1 ≤ c) :
    StrictAntiOn (splitgain18D c) (Icc 1 √c) := by
  apply strictAntiOn_of_deriv_neg (convex_Icc _ _)
    ((splitgain18_cont hc).mono Icc_subset_Ici_self)
  intro t ht
  rw [interior_Icc] at ht
  have hp := zero_lt_one.trans ht.1
  have hh : t^2 < c := (lt_sqrt hp.le).mp ht.2
  rw [(splitgain18_diff hc hp).deriv]
  exact mul_neg_of_neg_of_pos
    (sub_neg.mpr ((one_lt_div (sq_pos_of_pos hp)).mpr hh)) (splitgain18_factor hc ht.1)

theorem splitgain18_rise (hc : 1 ≤ c) :
    StrictMonoOn (splitgain18D c) (Ici √c) := by
  apply strictMonoOn_of_deriv_pos (convex_Ici _)
    ((splitgain18_cont hc).mono (Ici_subset_Ici.mpr (splitgain18_sqrt hc)))
  intro t ht
  rw [interior_Ici] at ht
  have ht' : 1 < t := (splitgain18_sqrt hc).trans_lt ht
  have hp := zero_lt_one.trans ht'
  have hh : c < t^2 := (sqrt_lt (zero_le_one.trans hc) hp.le).mp ht
  rw [(splitgain18_diff hc hp).deriv]
  exact mul_pos (sub_pos.mpr ((div_lt_one (sq_pos_of_pos hp)).mpr hh)) (splitgain18_factor hc ht')

end Selection
