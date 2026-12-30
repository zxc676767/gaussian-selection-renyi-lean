import Curve9Cost
import Curve9Flat

/-! A centered exponential remainder estimate improves the score derivative
bound by cancellation of the first moment under the tilted law. -/
noncomputable section
open Real Set MeasureTheory
namespace Selection

theorem curve10_quartic {z : ℝ} (hz : 0 ≤ z) :
    z+z^2/2+z^3/6+z^4/24 ≤ exp z - 1 := by
  apply sub_nonneg.mp
  refine Profiles.chordNonneg (f := fun t => exp t - 1 - (t + t^2/2+t^3/6+t^4/24))
    (by norm_num) ?_ hz
  intro t ht
  have hi := hasDerivAt_id' t
  refine ⟨_, ((hasDerivAt_exp t).sub_const 1).sub
    (((hi.add ((hi.pow 2).div_const 2)).add ((hi.pow 3).div_const 6)).add
      ((hi.pow 4).div_const 24)),?_⟩
  have h : t+t^2/2+t^3/6 ≤ exp t - 1 := by
    rcases ht.eq_or_lt with e|e
    · rw [← e]; norm_num
    exact edge_exp_three e
  norm_num
  linarith only [h]

theorem curve10_remainder (z : ℝ) : z^3 ≤ 11/5*(exp z-1-z) := by
  rcases le_total 0 z with hz|hz
  · linarith only [curve10_quartic hz,sq_nonneg (11*z^2-38*z),sq_nonneg z]
  linarith only [add_one_le_exp z,mul_nonpos_of_nonneg_of_nonpos (sq_nonneg z) hz]

theorem curve10_correction {m : ℝ} (hm : 6 ≤ m) (t : ℝ) :
    gaussianOmega t*millsQ t + 3*(millsL t-m)*(1-millsV t) ≤ 1/3 := by
  rcases le_total (millsL t) m with h|h
  · have hv := gaussianOmega_second_lt_third t
    rw [(gaussianOmega_second t).deriv] at hv
    linarith only [hv,mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h)
      (sub_nonneg.mpr (millsV_lt_one t).le)]
  have ht : 5 ≤ t := by
    by_contra! hbad
    have hh := millsL_strict hbad
    unfold millsL at hh h
    linarith only [h,hh,hm,gaussianOmega_strictAnti.antitone (by norm_num : (0:ℝ) ≤ 5),
      strong_omega_zero.2]
  have he := mul_le_mul_of_nonneg_right (hm.trans h)
    (mul_nonneg (gaussianOmega_pos t).le (sq_nonneg (millsL t)))
  have hq : gaussianOmega t*millsQ t ≤ gaussianOmega t*(millsL t)^2 := by
    unfold millsQ
    exact mul_le_mul_of_nonneg_left (sub_le_self _ (millsV_pos t).le) (gaussianOmega_pos _).le
  have hr : (millsL t-m)*(1-millsV t) ≤ gaussianOmega t*(millsL t)^2 := by
    unfold millsV
    linarith only [mul_nonneg (show 0 ≤ m by linarith only [hm])
      (mul_pos (gaussianOmega_pos t) (millsL_pos t)).le]
  linarith only [he,hq,hr,gap8_mid_omega ht]

theorem curve10_point {m : ℝ} (hm : 6 ≤ m) (t : ℝ) :
    gaussianOmega t * (reg8R t-3*m*millsQ t+(3*m^2+26/5)*millsL t-m^3) ≤
      (11/5)*exp (1/2-m) * gaussianOmega (t-1) + (26/5*m-28/15)*gaussianOmega t := by
  have he := curve10_remainder (millsL t-m)
  have hv := curve10_correction hm t
  have hp := mul_le_mul_of_nonneg_left (reg8_translate t) (exp_pos (1/2-m)).le
  rw [← mul_assoc,← exp_add,show 1/2-m+(millsL t-1/2) = millsL t-m by ring] at hp
  have h0 : reg8R t-3*m*millsQ t+(3*m^2+26/5)*millsL t-m^3 ≤
      (11/5)*exp (millsL t-m)+(26/5*m-28/15) := by
    unfold reg8R millsQ
    unfold millsQ at hv
    linarith only [he,hv]
  linarith only [hp, mul_le_mul_of_nonneg_left h0 (gaussianOmega_pos t).le]

end Selection
