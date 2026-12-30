import Gap8Scalar

/-! Estimates for the tiny positive-axis Mills correction. -/
noncomputable section
open Real
namespace Selection

theorem gap8_sharp_omega {t : ℝ} (ht : 64 ≤ t) :
    gaussianOmega t * (millsL t)^3 ≤ 1/20 := by
  have ht0 : 0 < t := by linarith
  have hl : millsL t ≤ 2*t := by
    unfold millsL
    linarith only [ht,gaussianOmega_strictAnti.antitone ht0.le,strong_omega_zero.2]
  have hphi : 1/2 ≤ gaussianPhi t := by
    rw [← short_phi_zero]
    exact gaussianPhi_mono ht0.le
  have hh := gaussianPhi_mul_omega t
  rw [strong_pdf_id] at hh
  have hw : gaussianOmega t ≤ exp (-(t^2)/2) := by
    linarith only [hh,mul_le_mul_of_nonneg_right hphi (gaussianOmega_pos t).le,
      mul_lt_mul_of_pos_right strong_omega_zero.2 (exp_pos (-(t^2)/2)),exp_pos (-(t^2)/2)]
  refine (mul_le_mul hw (pow_le_pow_left₀ (millsL_pos t).le hl 3)
    (pow_nonneg (millsL_pos _).le _) (exp_pos _).le).trans ?_
  have h : t^2/8 ≤ exp (t^2/8) := by linarith only [add_one_le_exp (t^2/8)]
  have h2 := pow_le_pow_left₀ (by positivity : (0:ℝ) ≤ t^2/8) h 4
  rw [← exp_nat_mul,show (↑(4:ℕ):ℝ)*(t^2/8)=t^2/2 by push_cast;ring] at h2
  rw [neg_div,exp_neg,inv_mul_le_iff₀ (exp_pos _)]
  linarith only [h2,mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 64) ht 5) (pow_nonneg ht0.le 3),pow_pos ht0 3]

theorem gap8_sharp_correction {m : ℝ} (hm : 256 ≤ m) (t : ℝ) :
    m*(gaussianOmega t * millsQ t) + (3*m*(millsL t-m)+4)*(1-millsV t) ≤ 1/2 := by
  have hm0 : 0 < m := by linarith
  have h0 := millsL_pos t
  have hw := gaussianOmega_pos t
  have h : m*(gaussianOmega t * millsQ t) + (3*m*(millsL t-m)+4)*(1-millsV t)
      ≤ (m*(4*millsL t-3*m)+4)*(millsL t*gaussianOmega t) := by
    have hh := mul_nonneg (mul_pos hm0 hw).le (millsV_pos t).le
    unfold millsQ
    unfold millsV at hh ⊢
    linarith only [hh]
  refine h.trans ?_
  rcases le_total (millsL t) (m/2) with he|he
  · have hu : m*(4*millsL t-3*m)+4 ≤ 0 := by
      linarith only [mul_le_mul_of_nonneg_left he hm0.le,hm,
        mul_le_mul_of_nonneg_left hm hm0.le]
    exact le_trans (mul_nonpos_of_nonpos_of_nonneg hu (mul_pos h0 hw).le) (by norm_num)
  have ht : 64 ≤ t := by
    by_contra! hbad
    have hh := millsL_strict hbad
    unfold millsL at hh he
    linarith only [he,hh,hm,gaussianOmega_strictAnti.antitone (by norm_num : (0:ℝ) ≤ 64),
      strong_omega_zero.2]
  have hu : m*(4*millsL t-3*m)+4 ≤ 9*(millsL t)^2 := by
    linarith only [mul_le_mul_of_nonneg_left he h0.le, sq_nonneg m,hm,he,
      mul_le_mul_of_nonneg_left hm h0.le]
  linarith only [mul_le_mul_of_nonneg_right hu (mul_pos h0 hw).le,gap8_sharp_omega ht]


theorem gap8_sharp_cube {a d : ℝ} (hd : 0 ≤ d) :
    (a-d)^3 ≤ a^2/8+2*a^4 := by
  rcases le_total a d with h|h
  · have hn := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) (sq_nonneg (a-d))
    linarith only [hn,sq_nonneg a,sq_nonneg (a^2)]
  have h3 := pow_le_pow_left₀ (sub_nonneg.mpr h) (sub_le_self a hd) 3
  linarith only [h3,sq_nonneg (a^2-a/4)]

theorem gap8_sharp_scalar {m l : ℝ} (hm : 256 ≤ m) (hl : l ≤ m)
    (hd : m*(m-l)^2 ≤ 4) (t : ℝ) :
    let a := millsL t-l
    let s := millsL t-m
    m*s^3 + 4*s^2 + m*(gaussianOmega t * millsQ t) + (3*m*s+4)*(1-millsV t) - 7/4 ≤
      (m/4*a^2-1) + 8*(m/4*a^4-3*a^2) := by
  dsimp only
  have hc := gap8_sharp_cube (a := millsL t-l) (sub_nonneg.mpr hl)
  rw [show millsL t-l-(m-l) = millsL t-m by ring] at hc
  have hh : (m-l)^2 ≤ 1/64 := by
    linarith only [hd,mul_le_mul_of_nonneg_right hm (sq_nonneg (m-l))]
  have h2 : (millsL t-m)^2 ≤ 2*((millsL t-l)^2+(m-l)^2) := by
    linarith only [sq_nonneg (millsL t-l+(m-l))]
  linarith only [mul_le_mul_of_nonneg_left hc (show 0 ≤ m by linarith only [hm]),h2,hh,
    gap8_sharp_correction hm t,mul_le_mul_of_nonneg_right hm (sq_nonneg (millsL t-l))]

theorem gap8_sharp_algebra {m a h w v : ℝ} :
    m*(h*(a^2-v)) + (-3*m^2+4)*(a^2-v) +
      (3*m^3-8*m+3*m)*a + (-m^4+4*m^2-3*m^2+9/4)
      = m*((2*a*v-w*(a^2-v))-(a^2-v)*(a-h)) +
        (m*(a-m)^3+4*(a-m)^2+m*(w*(a^2-v))+(3*m*(a-m)+4)*(1-v)-7/4) := by
  ring

end Selection
