import ZoneQMass
import ConeMass

/-! A single positive integrable majorant bounds the three real node
integrands. The estimates at -10 and 20 use only real Gaussian tails. -/
noncomputable section
open Real MeasureTheory ProbabilityTheory Set
namespace Selection

theorem zoneQ_exp_tail : 20 * exp (-128) < 1/10^54 := by
  have h := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2.71)
    (by linarith only [exp_one_gt_d9] : (2.71:ℝ) ≤ exp 1) 128
  rw [← Real.exp_nat_mul] at h
  have he : 20 * 10^54 < exp 128 :=
    lt_of_lt_of_le (by norm_num : (20:ℝ) * 10^54 < 2.71^128) (by simpa using h)
  rw [exp_neg,← div_eq_mul_inv,div_lt_div_iff₀ (exp_pos _) (by norm_num),one_mul]
  exact he

theorem zoneQ_left_cdf : 20 * gaussianPhi (-10)^3 < 1/10^54 := by
  have h : gaussianPhi (-10) ≤ exp (-50) := by
    have he := cone_phi_shift 0 10 (by norm_num)
    rw [show (0:ℝ)-10 = -10 by ring,show (10:ℝ)*0-10^2/2 = -50 by ring] at he
    exact he.trans (mul_le_of_le_one_right (exp_pos _).le (gaussianPhi_le_one _))
  have ht := pow_le_pow_left₀ (gaussianPhi_pos _).le h 3
  rw [← exp_nat_mul] at ht
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left
    (ht.trans (exp_le_exp.mpr (by norm_num : ((3:ℕ):ℝ)*(-50) ≤ -128))) (by norm_num))
      zoneQ_exp_tail

theorem zoneQ_right_loss : 4 * normalLoss 16 < 1/10^54 := by
  have he := tilt_ratio_eq 0 16
  rw [zero_add,show -(0*16:ℝ)-16^2/2 = -128 by ring] at he
  have hphi := (div_le_one (gaussianPhi_pos 16)).mpr
    (gaussianPhi_mono (show (0:ℝ) ≤ 16 by norm_num))
  have hω : gaussianOmega 16 ≤ exp (-128) * gaussianOmega 0 :=
    (div_le_iff₀ (gaussianOmega_pos 0)).mp
      (he.trans_le (mul_le_of_le_one_right (exp_pos _).le hphi))
  have h0 := zoneQ_mills_zero
  rw [millsL,zero_add] at h0
  have h16 : 1 ≤ millsL 16 := by unfold millsL;linarith only [gaussianOmega_pos 16]
  have hh := (le_mul_of_one_le_left (normalLoss_pos 16).le h16).trans
    ((mills_loss_strict 16).le.trans (hω.trans (mul_le_of_le_one_right (exp_pos _).le h0)))
  linarith only [hh,exp_pos (-128),zoneQ_exp_tail]

def zoneQMajor (r : ℝ → ℝ) (t : ℝ) :=
  4 * (momentZoneG r t * gaussianOmega (t-4))

variable {r : ℝ → ℝ}

theorem zoneQMajor_int (hr : MomentZoneRate r) : Integrable (zoneQMajor r) :=
  ((momentZoneG_kernel hr).2.2 4).const_mul 4

theorem zoneQMajor_pos (r : ℝ → ℝ) (t : ℝ) : 0 < zoneQMajor r t :=
  mul_pos (by norm_num) (mul_pos (momentZoneG_pos _ _) (gaussianOmega_pos _))

theorem zoneQ_G_cube (hr : MomentZoneRate r) (t : ℝ) :
    momentZoneG r t ≤ (gaussianPhi t)^3 := by
  apply (momentZoneG_le hr t).trans
  apply le_of_eq
  unfold tiltR
  rw [← show ((3:ℕ):ℝ) = 3 by norm_num,exp_nat_mul,exp_log (gaussianPhi_pos _)]

theorem zoneQ_left_majorant (hr : MomentZoneRate r) {t : ℝ} (ht : t ≤ -10) :
    zoneQMajor r t ≤ 20 * gaussianPhi (-10)^2 * gaussianPDFReal 0 1 t := by
  have hL := millsL_strict.monotone (show t-4 ≤ t by linarith)
  have h0 := millsL_pos t
  unfold millsL at hL h0
  have hw : gaussianOmega (t-4) ≤ 5 * gaussianOmega t := by linarith only [hL,h0,ht]
  have hG : momentZoneG r t ≤ gaussianPhi (-10)^2 * gaussianPhi t := by
    apply (zoneQ_G_cube hr t).trans
    rw [pow_succ]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (gaussianPhi_pos _).le
      (gaussianPhi_mono ht) 2) (gaussianPhi_pos _).le
  have h := mul_le_mul hG hw (gaussianOmega_pos _).le
    (mul_nonneg (sq_nonneg _) (gaussianPhi_pos _).le)
  rw [zoneQMajor,← gaussianPhi_mul_omega]
  linarith only [h]

theorem zoneQ_left_tail (hr : MomentZoneRate r) :
    (∫ t in Iic (-10:ℝ), zoneQMajor r t) < 1/10^54 := by
  have hi := (integrable_gaussianPDFReal 0 1).const_mul (20 * gaussianPhi (-10)^2)
  have h := setIntegral_mono_on (zoneQMajor_int hr).integrableOn hi.integrableOn
    measurableSet_Iic (fun _ ht => zoneQ_left_majorant hr ht)
  have he : (∫ t in Iic (-10:ℝ), gaussianPDFReal 0 1 t) = gaussianPhi (-10) := by
    rw [integral_Iic_eq_integral_Iio,gaussianPhi_density]
  rw [integral_mul_left,he] at h
  linarith only [h,zoneQ_left_cdf]

theorem zoneQ_right_tail (hr : MomentZoneRate r) :
    (∫ t in Ioi (20:ℝ), zoneQMajor r t) < 1/10^54 := by
  have h (t : ℝ) : zoneQMajor r t ≤ 4 * gaussianOmega (t-4) := by
    have hg := ((momentZoneG_le hr t).trans (tiltR_bound (by norm_num) t)).trans
      (gaussianPhi_le_one t)
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (gaussianOmega_pos _).le hg)
      (by norm_num)
  have he := integral_mono (zoneQMajor_int hr).integrableOn
    ((mills_tail_integrable 20 4).const_mul 4) h
  rw [integral_mul_left,mills_tail_integral,show (20:ℝ)-4 = 16 by norm_num] at he
  exact he.trans_lt zoneQ_right_loss

end Selection
