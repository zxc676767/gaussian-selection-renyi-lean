import Run18SplitGainTurn

/-! Invertible total mass on the larger-root branch. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection


variable {c t u x y m : ℝ}

theorem splitgain18_mass_strict (hc : 1 ≤ c) :
    StrictMonoOn (splitgain18M c) (Ici √c) := by
  have h0 := zero_lt_one.trans_le (splitgain18_sqrt hc)
  apply strictMonoOn_of_deriv_pos (convex_Ici _)
  · exact fun _ hx => (splitgain18_mass (h0.trans_le hx) c).continuousAt.continuousWithinAt
  intro t ht
  rw [interior_Ici] at ht
  have hp : 0 < t := h0.trans ht
  have hh := (sqrt_lt (zero_le_one.trans hc) hp.le).mp ht
  rw [(splitgain18_mass hp c).deriv]
  exact sub_pos.mpr ((div_lt_one (sq_pos_of_pos hp)).mpr hh)

theorem splitgain18_omit (hc : 1 ≤ c) (ht : 1 < t)
    (hh : 0 ≤ splitgain18D c t) : √c < t := by
  by_contra! hu
  have h := splitgain18_fall hc (left_mem_Icc.mpr (splitgain18_sqrt hc))
    (show t ∈ Icc 1 √c from ⟨ht.le,hu⟩) ht
  exact ((h.trans_eq (splitgain18_one hc)).not_le hh)

end Selection
