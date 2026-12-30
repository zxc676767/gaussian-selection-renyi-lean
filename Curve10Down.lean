import Curve10Hazard
import Curve10Affine

noncomputable section
open Real Set
namespace Selection
variable {β m t k r d : ℝ}

theorem curve10_log_ridge (hm : 5.9 ≤ m) (hd : 0 ≤ d)
    (he : r * gaussianOmega d = m) (hr : 1 ≤ r) :
    0.9*d ≤ log r-log (1+r)/2 := by
  have hphi : 1/2 ≤ gaussianPhi d := by
    rw [← short_phi_zero]
    exact gaussianPhi_mono hd
  have hh := gaussianPhi_mul_omega d
  rw [strong_pdf_id] at hh
  have hw : gaussianOmega d ≤ 0.8*exp (-(d^2)/2) := by
    linarith only [hh,mul_le_mul_of_nonneg_right hphi (gaussianOmega_pos d).le,
      mul_lt_mul_of_pos_right strong_omega_zero.2 (exp_pos (-(d^2)/2))]
  have hr0 : 0 < r := by linarith
  have hr' : 7 ≤ r := by
    have hω : gaussianOmega d ≤ 0.8 := by
      linarith only [gaussianOmega_strictAnti.antitone hd,strong_omega_zero.2]
    linarith only [he,hm,mul_le_mul_of_nonneg_left hω hr0.le]
  have h2 : exp 1.9 ≤ 7 := by
    have ht := pow_le_pow_left₀ (exp_pos 1).le (show exp 1 ≤ 2.72 by linarith [exp_one_lt_d9]) 2
    rw [← exp_nat_mul] at ht
    norm_num at ht
    have h₁ := mul_le_mul_of_nonneg_left (add_one_le_exp 0.1) (exp_pos 1.9).le
    rw [← exp_add,show (1.9:ℝ)+0.1=2 by norm_num] at h₁
    linarith only [ht,h₁]
  have hl : d^2/2+1.9 ≤ log r := by
    rw [le_log_iff_exp_le hr0]
    apply le_of_mul_le_mul_right _ (exp_pos (-(d^2)/2))
    rw [← exp_add,show d^2/2+1.9+ -(d^2)/2 = 1.9 by ring]
    linarith only [h2,hm,he,mul_le_mul_of_nonneg_left hw hr0.le]
  have h := log_le_log (by positivity : 0 < 1+r) (show 1+r ≤ 1.2*r by linarith only [hr'])
  rw [log_mul (by norm_num) hr0.ne'] at h
  linarith only [hl,h,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<1.2),sq_nonneg (d-1.8)]

theorem curve10_down (hb : 0 < β) (hb0 : β ≤ 1/100)
    (hm : 5.9 ≤ m) (ht : t ≤ m) (hd : m-t ≤ 3)
    (hf : 5/4 ≤ m-t → 7.3 ≤ m)
    (he : r * gaussianOmega (m-t) = m) (hr : 1 ≤ r)
    (h : β*m^2 ≤ 1.11)
    (hk : k ≤ m^2/2 + m*hazardScale (m-t) - (log r-log (1+r)/2)) :
    β*k < log (1+β*t*m) := by
  have h1 := curve10_log_ridge hm (sub_nonneg.mpr ht) he hr
  have h2 := curve10_hazard (sub_nonneg.mpr ht) hd
  have h3 : k ≤ 0.5*m^2+(0.875-0.18*(m-t))*m-0.9*(m-t) := by
    linarith only [hk,h1,mul_le_mul_of_nonneg_left h2 (show 0 ≤ m by linarith only [hm])]
  simpa only [sub_sub_cancel] using curve10_affine hb hb0 hm (sub_nonneg.mpr ht) hd hf h h3

end Selection
