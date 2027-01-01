import Run18FloorRoot

/-! A quadratic-logarithmic comparison up to the test scale z. -/
noncomputable section
open Real Set
namespace Selection

def floor18Arc (z y : ℝ) := z*y-y^2/2-z*log (1+y)

theorem floor18_arc_d {y : ℝ} (z : ℝ) (hy : 0 ≤ y) :
    HasDerivAt (floor18Arc z) (y*(z-1-y)/(1+y)) y := by
  have hp : 0 < 1+y := by positivity
  convert (((hasDerivAt_id' y).const_mul z).sub (((hasDerivAt_id' y).pow 2).div_const 2)).sub
    ((((hasDerivAt_id' y).const_add 1).log hp.ne').const_mul z) using 1
  field_simp
  ring

theorem floor18_arc {z y : ℝ} (hz : floor18Z < z) (hy : 0 < y) (he : y ≤ z) :
    0 < floor18Arc z y := by
  have hd : 0 < z-1 := sub_pos.mpr (floor18_root.1.trans hz)
  rcases le_total y (z-1) with hl|hl
  · have hf : StrictMonoOn (floor18Arc z) (Icc 0 (z-1)) := by
      apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
      · exact fun _ ht => (floor18_arc_d z ht.1).continuousAt.continuousWithinAt
      intro t ht
      rw [interior_Icc] at ht
      rw [(floor18_arc_d z ht.1.le).deriv]
      exact div_pos (mul_pos ht.1 (sub_pos.mpr ht.2)) (add_pos zero_lt_one ht.1)
    simpa [floor18Arc] using hf (left_mem_Icc.mpr hd.le) ⟨hy.le,hl⟩ hy
  have hf : StrictAntiOn (floor18Arc z) (Icc (z-1) z) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc _ _)
    · exact fun _ ht => (floor18_arc_d z (hd.le.trans ht.1)).continuousAt.continuousWithinAt
    intro t ht
    rw [interior_Icc] at ht
    have hp := hd.trans ht.1
    rw [(floor18_arc_d z hp.le).deriv]
    exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hp (sub_neg.mpr ht.1))
      (add_pos zero_lt_one hp)
  have hm : 0 < floor18Arc z z := by
    rw [show floor18Arc z z = z*floor18G z by unfold floor18Arc floor18G;ring]
    exact mul_pos (floor18_z_pos.trans hz) (floor18_positive hz)
  exact hm.trans_le (hf.antitoneOn ⟨hl,he⟩ ⟨hl.trans he,le_rfl⟩ he)

end Selection
