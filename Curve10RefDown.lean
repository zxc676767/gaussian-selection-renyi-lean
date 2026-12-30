import Curve10RefAffine
import Curve10All

noncomputable section
open Real Set
namespace Selection
variable {β m t k r d : ℝ}

theorem curve10_ref_ridge (hm : 6.14 ≤ m) (hd : 0 ≤ d)
    (he : r * gaussianOmega d = m) (hr : 1 ≤ r) :
    0.965*d ≤ log r-log (1+r)/2 := by
  have hphi : 1/2 ≤ gaussianPhi d := by
    rw [← short_phi_zero]
    exact gaussianPhi_mono hd
  have hh := gaussianPhi_mul_omega d
  rw [strong_pdf_id] at hh
  have hw : gaussianOmega d ≤ 0.8*exp (-(d^2)/2) := by
    linarith only [hh,mul_le_mul_of_nonneg_right hphi (gaussianOmega_pos d).le,
      mul_lt_mul_of_pos_right strong_omega_zero.2 (exp_pos (-(d^2)/2))]
  have hr0 : 0 < r := by linarith
  have hr' : 7.6 ≤ r := by
    have hω : gaussianOmega d ≤ 0.8 := by
      linarith only [gaussianOmega_strictAnti.antitone hd,strong_omega_zero.2]
    linarith only [he,hm,mul_le_mul_of_nonneg_left hω hr0.le]
  have h2 : exp 2 ≤ 7.5 := by
    have ht := pow_le_pow_left₀ (exp_pos 1).le (show exp 1 ≤ 2.72 by linarith [exp_one_lt_d9]) 2
    rw [← exp_nat_mul] at ht
    norm_num at ht
    linarith only [ht]
  have hl : d^2/2+2 ≤ log r := by
    rw [le_log_iff_exp_le hr0]
    apply le_of_mul_le_mul_right _ (exp_pos (-(d^2)/2))
    rw [← exp_add,show d^2/2+2+ -(d^2)/2 = 2 by ring]
    linarith only [h2,hm,he,mul_le_mul_of_nonneg_left hw hr0.le]
  have h := log_le_log (by positivity : 0 < 1+r) (show 1+r ≤ 1.132*r by linarith only [hr'])
  rw [log_mul (by norm_num) hr0.ne'] at h
  linarith only [hl,h,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<1.132),sq_nonneg (d-1.93)]

theorem curve10_ref_down (hb : 0 < β) (hb0 : β ≤ 1/70)
    (hm : 5 ≤ m) (ht : t ≤ m) (hd : m-t ≤ 2.6)
    (hf : 5/4 ≤ m-t → 6.14 ≤ m)
    (he : r * gaussianOmega (m-t) = m) (hr : 1 ≤ r)
    (h : β*m^2 ≤ 1.11)
    (hk : k ≤ m^2/2 + m*hazardScale (m-t) - (log r-log (1+r)/2)) :
    β*k < log (1+β*t*m) := by
  have h2 := curve10_hazard (sub_nonneg.mpr ht) (by linarith only [hd])
  have h3 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ m by linarith only [hm])
  rcases le_or_gt 6.14 m with h6|h6
  · have h1 := curve10_ref_ridge h6 (sub_nonneg.mpr ht) he hr
    have h4 : k ≤ 0.5*m^2+(0.875-0.18*(m-t))*m-0.965*(m-t) := by
      linarith only [hk,h1,h3]
    simpa only [sub_sub_cancel] using curve10_ref_affine hb hb0 h6 (sub_nonneg.mpr ht) hd h h4
  have hd' : m-t ≤ 5/4 := le_of_not_gt fun h => h6.not_le (hf h.le)
  have hr0 : 0 < r := by linarith
  have hr2 : 2 ≤ r := by
    have hω : gaussianOmega (m-t) ≤ 0.8 := by
      linarith only [gaussianOmega_strictAnti.antitone (sub_nonneg.mpr ht),strong_omega_zero.2]
    linarith only [he,hm,mul_le_mul_of_nonneg_left hω hr0.le]
  have hr' := log_le_log (by positivity : 0 < 1+r)
    (show 1+r ≤ r*r by linarith only [hr2,mul_le_mul_of_nonneg_right hr2 hr0.le])
  rw [log_mul hr0.ne' hr0.ne'] at hr'
  have h4 : k ≤ 0.5*m^2+(0.875-0.18*(m-t))*m := by linarith only [hk,hr',h3]
  simpa only [sub_sub_cancel] using curve10_ref_affine_low hb hb0 hm h6.le
    (sub_nonneg.mpr ht) hd' h4

theorem curve10_ref_over (hb : 0 < β) (hb0 : β ≤ 1/70)
    (hm : 5 ≤ m) (ht : 0 < t) (hd : 2.6 ≤ m-t)
    (h : β*m^2 ≤ 1.11) (hk : k ≤ 3*t+t^2/2) :
    β*k < log (1+β*t*m) := by
  have hp : 0 < m := by linarith only [hm]
  have ht' : t ≤ m-2.6 := by linarith only [hd]
  have h1 : (3+(m-2.6)/2)*(2.02+0.92*β*m*(m-2.6)) ≤ 2*m := by
    have h2 : 0 ≤ m-2.6 := by linarith only [hm]
    rcases le_total m 8.82 with h8|h8
    · have h3 := mul_le_mul_of_nonneg_right hb0
        (show 0 ≤ (3+(m-2.6)/2)*(m*(m-2.6)) by positivity)
      have hr : m-5 ≤ 3.82 := by linarith only [h8]
      have h4 := sub_nonneg.mpr hm
      linarith only [h3,h4,hr,mul_le_mul_of_nonneg_right hr h4,
        mul_le_mul_of_nonneg_right hr (sq_nonneg (m-5))]
    apply le_of_mul_le_mul_left _ hp
    have h3 := mul_le_mul_of_nonneg_right h
      (show 0 ≤ (3+(m-2.6)/2)*(m-2.6) by positivity)
    linarith only [h3,h8,sq_nonneg (m-8.82)]
  have h2 := (mul_le_mul (show 3+t/2 ≤ 3+(m-2.6)/2 by linarith only [ht'])
      (show 2.02+0.92*β*m*t ≤ 2.02+0.92*β*m*(m-2.6) by
        linarith only [mul_le_mul_of_nonneg_left ht' (mul_pos hb hp).le])
      (by positivity) (by linarith only [hm])).trans h1
  apply lt_of_le_of_lt _ (curve10_ref_log (show 0 < β*t*m by positivity))
  rw [le_div_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left h2 (mul_pos hb ht).le,
    mul_le_mul_of_nonneg_right hk (show 0 ≤ β*(2.02+0.92*β*m*t) by positivity)]

end Selection
