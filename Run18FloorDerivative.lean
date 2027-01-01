import Run18FloorRoot
import Mathlib.Analysis.SpecialFunctions.Sqrt

noncomputable section
open Real Set
namespace Selection

theorem floor18_a_d (x : ℝ) : HasDerivAt floor18A (exp (-x/2)/2) x := by
  convert (((hasDerivAt_id' x).neg.div_const 2).exp.const_sub 1) using 1
  ring

theorem floor18_f_d {x : ℝ} (hx : 0 < x) :
    HasDerivAt floor18F ((1-(1+x)*exp (-x/2))/(2*√x*(floor18A x)^2)) x := by
  have ha := floor18_a_pos hx
  have hs := sqrt_pos.mpr hx
  convert (Real.hasDerivAt_sqrt hx.ne').div (floor18_a_d x) ha.ne' using 1
  rw [div_mul_eq_div_div]
  congr 1
  field_simp
  unfold floor18A
  linarith only [congrArg (fun w => (w * √x)*exp (-x/2)) (sq_sqrt hx.le)]

theorem floor18_sign (x : ℝ) :
    1-(1+x)*exp (-x/2) = (exp (x/2)-(1+x))*exp (-x/2) := by
  rw [sub_mul,←exp_add,show x/2 + -x/2 = 0 by ring,exp_zero]

theorem floor18_f_left : StrictAntiOn floor18F (Ioc 0 floor18Z) := by
  apply strictAntiOn_of_deriv_neg (convex_Ioc _ _)
  · exact fun _ h => (floor18_f_d h.1).continuousAt.continuousWithinAt
  intro t ht
  rw [interior_Ioc] at ht
  have hx := ht.1
  have ha := floor18_a_pos hx
  have h : exp (t/2) < 1+t :=
    (lt_log_iff_exp_lt (by positivity)).mp (sub_neg.mp (floor18_negative hx ht.2))
  rw [(floor18_f_d hx).deriv,floor18_sign]
  exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (sub_neg.mpr h) (exp_pos _))
    (by positivity)

theorem floor18_f_right : StrictMonoOn floor18F (Ici floor18Z) := by
  apply strictMonoOn_of_deriv_pos (convex_Ici _)
  · exact fun _ h => (floor18_f_d (floor18_z_pos.trans_le h)).continuousAt.continuousWithinAt
  intro t ht
  rw [interior_Ici,mem_Ioi] at ht
  have hx := floor18_z_pos.trans ht
  have ha := floor18_a_pos hx
  have h : 1+t < exp (t/2) :=
    (log_lt_iff_lt_exp (by positivity)).mp (sub_pos.mp (floor18_positive ht))
  rw [(floor18_f_d hx).deriv,floor18_sign]
  exact div_pos (mul_pos (sub_pos.mpr h) (exp_pos _)) (by positivity)

end Selection
