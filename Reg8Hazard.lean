import NearMoments
import ShortHazard

/-! Centred third moments of the reverse hazard. A one-unit translation
gives an exponential majorant that remains integrable for every kernel. -/
noncomputable section
open Real
namespace Selection

def reg8R (t : ℝ) :=
  (millsL t)^3 - 3*millsL t*millsV t + gaussianOmega t*millsQ t

theorem reg8_translate (t : ℝ) :
    exp (millsL t - 1/2) * gaussianOmega t ≤ gaussianOmega (t-1) := by
  let f (z : ℝ) := log (gaussianOmega z)+z^2/2
  have hd (z : ℝ) : HasDerivAt f (-gaussianOmega z) z := by
    convert (gaussianOmega_log_deriv z).add (((hasDerivAt_id' z).pow 2).div_const 2) using 1
    unfold millsL
    norm_num
  obtain ⟨z,hz,he⟩ := exists_hasDerivAt_eq_slope f (fun z => -gaussianOmega z)
    (show t-1 < t by linarith) (fun z _ => (hd z).continuousAt.continuousWithinAt)
    (fun z _ => hd z)
  rw [show t-(t-1)=1 by ring,div_one] at he
  rw [← log_le_log_iff (mul_pos (exp_pos _) (gaussianOmega_pos _)) (gaussianOmega_pos _),
    log_mul (exp_pos _).ne' (gaussianOmega_pos _).ne',log_exp]
  unfold f at he
  unfold millsL
  linarith only [he,gaussianOmega_strictAnti hz.2]

theorem reg8_cube {r : ℝ} (hr : 0 ≤ r) : r^3 ≤ (3/2)*exp r := by
  have hb := pow_le_pow_left₀ (show 0 ≤ r/3 by positivity)
    (show r/3 ≤ exp (r/3-1) by linarith [add_one_le_exp (r/3-1)]) 3
  have hc : 18 ≤ (exp 1)^3 := by
    linarith only [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2.7)
      (show (2.7:ℝ) ≤ exp 1 by linarith [exp_one_gt_d9]) 3]
  have hd := mul_le_mul hb hc (by norm_num) (by positivity)
  rw [← mul_pow,← exp_add,← exp_nat_mul,
    show (3:ℕ)*((r/3-1)+1) = r by norm_num;ring] at hd
  linarith only [hd]

theorem reg8_centered {r v : ℝ} (hv : 0 ≤ v) (hv' : v ≤ 1) :
    r^3 - 3*r*v ≤ (3/2)*exp r + 2 := by
  rcases le_total 0 r with hr|hr
  · linarith only [reg8_cube hr,mul_nonneg hr hv]
  linarith only [mul_nonneg_of_nonpos_of_nonpos hr (sub_nonpos.mpr hv'),
    mul_nonneg (sq_nonneg (r+1)) (show 0 ≤ 2-r by linarith),exp_pos r]

theorem reg8_point (t m : ℝ) :
    gaussianOmega t * (reg8R t-3*m*millsQ t+3*m^2*millsL t-m^3) ≤
      (3/2)*exp (1/2-m) * gaussianOmega (t-1) + 7/3*gaussianOmega t := by
  have he := reg8_centered (r := millsL t-m) (millsV_pos t).le (millsV_lt_one t).le
  have hv := gaussianOmega_second_lt_third t
  rw [(gaussianOmega_second t).deriv] at hv
  have hp := mul_le_mul_of_nonneg_left (reg8_translate t) (exp_pos (1/2-m)).le
  rw [← mul_assoc,← exp_add,show 1/2-m+(millsL t-1/2) = millsL t-m by ring] at hp
  have h0 : reg8R t-3*m*millsQ t+3*m^2*millsL t-m^3 ≤ (3/2)*exp (millsL t-m)+7/3 := by
    unfold reg8R millsQ
    unfold millsQ at hv
    linarith only [he,hv]
  linarith only [hp, mul_le_mul_of_nonneg_left h0 (gaussianOmega_pos t).le]

theorem reg8_dom (t : ℝ) :
    |gaussianOmega t * reg8R t| ≤ 8*gaussianOmega (t-1) := by
  have h1 := gaussianOmega_strictAnti (show t-1 < t by linarith)
  have h2 : exp (1/2) ≤ 3 := by
    linarith only [exp_le_exp.mpr (by norm_num : (1:ℝ)/2 ≤ 1),exp_one_lt_d9]
  have h3 := reg8_point t 0
  norm_num at h3
  have hL : millsL t ≤ exp (millsL t) := by linarith [add_one_le_exp (millsL t)]
  have ht := mul_le_mul_of_nonneg_left (reg8_translate t) (exp_pos (1/2)).le
  rw [← mul_assoc,← exp_add,show 1/2+(millsL t-1/2) = millsL t by ring] at ht
  have h4 : reg8R t ≥ -3*millsL t := by
    unfold reg8R
    linarith only [pow_nonneg (millsL_pos t).le 3,
      mul_le_mul_of_nonneg_left (millsV_lt_one t).le (millsL_pos t).le,
      mul_pos (gaussianOmega_pos t) (millsQ_pos t)]
  have h5 : exp (1/2) ≤ 2 := by
    have he : exp (1/2)*exp (1/2) = exp 1 := by rw [← exp_add];norm_num
    nlinarith only [he,exp_one_lt_d9,sq_nonneg (exp (1/2)-1)]
  apply abs_le.mpr
  constructor
  · linarith only [ht,mul_le_mul_of_nonneg_right hL (gaussianOmega_pos t).le,
      mul_le_mul_of_nonneg_right h5 (gaussianOmega_pos (t-1)).le,
      mul_le_mul_of_nonneg_left h4 (gaussianOmega_pos t).le,gaussianOmega_pos (t-1)]
  linarith only [h1,h3,mul_le_mul_of_nonneg_right h2 (gaussianOmega_pos (t-1)).le,
    gaussianOmega_pos (t-1)]

end Selection

