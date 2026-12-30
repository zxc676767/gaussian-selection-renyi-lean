import Tail9Neg
import Wr9Finish
import Mathlib.Analysis.Calculus.MeanValue

noncomputable section
open Real Set Filter
namespace Selection

theorem tail9_increasing {x y : ℝ} (hxy : x < y) (hx : 0 ≤ wr9P x) : wr9P x < wr9P y := by
  have hd : Differentiable ℝ wr9P := fun z => (wr9_p_diff z).differentiableAt
  obtain ⟨u,hu,hu'⟩ := ((eventually_lt_atBot x).and tail9_negative).exists
  obtain ⟨s,hs,hs'⟩ := exists_deriv_eq_slope wr9P hu hd.continuous.continuousOn hd.differentiableOn
  have hpos : 0 < deriv wr9P s := by
    rw [hs']
    exact div_pos (sub_pos.mpr (hu'.trans_le hx)) (sub_pos.mpr hu)
  rw [(wr9_p_diff s).deriv] at hpos
  have pos_of_div_pos_right {u v : ℝ} (hp : 0 < u/v) (hv : 0 ≤ v) : 0 < u := by
    rw [div_eq_mul_inv] at hp
    exact pos_of_mul_pos_left hp (inv_nonneg.mpr hv)
  have ha := pos_of_mul_pos_right (pos_of_div_pos_right hpos
    (mul_nonneg (sq_nonneg _) (sq_nonneg _))) (millsV_pos s).le
  obtain ⟨t,ht,ht'⟩ := exists_deriv_eq_slope wr9P hxy hd.continuous.continuousOn hd.differentiableOn
  have hb := wr9_direction (hs.2.trans ht.1) ha.le
  rw [(wr9_p_diff t).deriv] at ht'
  apply sub_pos.mp
  apply pos_of_div_pos_right _ (sub_pos.mpr hxy).le
  rw [← ht']
  exact div_pos (mul_pos (millsV_pos t) hb)
    (mul_pos (sq_pos_of_pos (millsL_pos t)) (sq_pos_of_pos (millsB_pos t)))

end Selection
