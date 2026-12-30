import NearExtremaRegular

/-! Estimates for the tiny positive-axis Mills correction. -/
noncomputable section
open Real
namespace Selection

theorem gap8_far_omega {t : ℝ} (ht : 4096 ≤ t) :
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
  have h : t^2/4 ≤ exp (t^2/4) := by linarith only [add_one_le_exp (t^2/4)]
  have h2 := pow_le_pow_left₀ (by positivity : (0:ℝ) ≤ t^2/4) h 2
  rw [← exp_nat_mul,show (↑(2:ℕ):ℝ)*(t^2/4)=t^2/2 by push_cast;ring] at h2
  rw [neg_div,exp_neg,inv_mul_le_iff₀ (exp_pos _)]
  linarith only [h2,mul_le_mul_of_nonneg_left ht (pow_nonneg ht0.le 3),pow_pos ht0 3]

theorem gap8_correction {m : ℝ} (hm : 16384 ≤ m) (t : ℝ) :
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
  have ht : 4096 ≤ t := by
    by_contra! hbad
    have hh := millsL_strict hbad
    unfold millsL at hh he
    linarith only [he,hh,hm,gaussianOmega_strictAnti.antitone (by norm_num : (0:ℝ) ≤ 4096),
      strong_omega_zero.2]
  have hu : m*(4*millsL t-3*m)+4 ≤ 9*(millsL t)^2 := by
    linarith only [mul_le_mul_of_nonneg_left he h0.le, sq_nonneg m,hm,he,
      mul_le_mul_of_nonneg_left hm h0.le]
  linarith only [mul_le_mul_of_nonneg_right hu (mul_pos h0 hw).le,gap8_far_omega ht]

end Selection
