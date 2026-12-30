import Gap8Sharp

/-! Estimates for the tiny positive-axis Mills correction. -/
noncomputable section
open Real
namespace Selection

theorem gap8_mid_omega {t : ℝ} (ht : 5 ≤ t) :
    gaussianOmega t * (millsL t)^3 ≤ 1/32 := by
  have ht0 : 0 < t := by linarith
  have hl : millsL t ≤ (6/5)*t := by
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
  have h8 : 2500 ≤ exp 8 := by
    rw [show (8:ℝ) = (↑(8:ℕ):ℝ)*1 by norm_num,exp_nat_mul]
    exact (show (2500:ℝ) ≤ (8/3)^8 by norm_num).trans
      (pow_le_pow_left₀ (by norm_num) (by linarith only [exp_one_gt_d9]) 8)
  have hsq := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 5) ht 2
  have h : 9/100*t^2 ≤ exp (t^2/4-4) := by
    linarith only [hsq,add_one_le_exp (t^2/4-4)]
  have h2 := pow_le_pow_left₀ (by positivity : (0:ℝ) ≤ 9/100*t^2) h 2
  rw [← exp_nat_mul] at h2
  have h3 := mul_le_mul h8 h2 (by positivity) (exp_pos _).le
  rw [← exp_add,show 8+(↑(2:ℕ):ℝ)*(t^2/4-4)=t^2/2 by push_cast;ring] at h3
  rw [neg_div,exp_neg,inv_mul_le_iff₀ (exp_pos _)]
  linarith only [h3,mul_le_mul_of_nonneg_right ht (pow_nonneg ht0.le 3),pow_pos ht0 3]

theorem gap8_mid_correction {m : ℝ} (hm : 12 ≤ m) (t : ℝ) :
    m*(gaussianOmega t * millsQ t) + (3*m*(millsL t-m)+4)*(1-millsV t) ≤ 1/16 := by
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
  have ht : 5 ≤ t := by
    by_contra! hbad
    have hh := millsL_strict hbad
    unfold millsL at hh he
    linarith only [he,hh,hm,gaussianOmega_strictAnti.antitone (by norm_num : (0:ℝ) ≤ 5),
      strong_omega_zero.2]
  have hu : m*(4*millsL t-3*m)+4 ≤ 2*(millsL t)^2 := by
    linarith only [sq_nonneg (3*m-2*millsL t),hm,he,
      mul_le_mul_of_nonneg_left hm h0.le,mul_le_mul_of_nonneg_left he h0.le]
  linarith only [mul_le_mul_of_nonneg_right hu (mul_pos h0 hw).le,gap8_mid_omega ht]


theorem gap8_floor : 1 ≤ millsL (7/10) := by
  have hh := gaussianPhi_mul_omega (7/10)
  rw [strong_pdf_id] at hh
  have hu := mul_le_mul_of_nonneg_right (gaussianPhi_le_one (7/10)) (gaussianOmega_pos (7/10)).le
  have he := mul_le_mul_of_nonneg_left (add_one_le_exp (-((7/10)^2)/2))
    (show 0 ≤ gaussianOmega 0/2 by linarith only [strong_omega_zero.1])
  unfold millsL
  linarith only [hh,he,hu,strong_omega_zero.1]

end Selection
