import ThresholdTail
import LongRatio
import TailCert

noncomputable section
open Real Set
namespace Selection
open SharpGap

theorem tail_delta {v W L : ℝ} (hv : 0 < v) (hw : 0 < W)
    (ht : (v^2+2)/(v^3+3*v) ≤ W)
    (hl : log (2.52/W) ≤ L) (hh : 1 ≤ v^2/2+L) :
    hazardScale (-v) - v/2 ≤ W*(v^2/2+L) - v/2 := by
  let u := 1 / gaussianOmega (-v)
  have hu : 0 < u := div_pos one_pos (gaussianOmega_pos _)
  have hs : 0 < √(2*π) := by positivity
  have hw' : 0 < wo v := exp_pos _
  have hφ : gaussianPhi (-v) = ga*wo v*u := by
    have hh' := gaussianPhi_mul_omega (-v)
    rw [triad_pdf_even,pdf_eq] at hh'
    unfold u
    rw [← hh',mul_one_div,mul_div_cancel_right₀ _ (gaussianOmega_pos _).ne']
  have hu' : u ≤ W := by
    apply le_of_mul_le_mul_left _ (mul_pos ga_pos hw')
    rw [← hφ]
    have ht' := gaussian_tail_bound hv
    rw [mul_div_assoc] at ht'
    exact le_trans (by linarith only [triad_phi_add_neg v,ht'] :
      gaussianPhi (-v) ≤ ga*wo v*((v^2+2)/(v^3+3*v)))
      (mul_le_mul_of_nonneg_left ht (mul_pos ga_pos hw').le)
  have hH : normalLoss (-v) = v^2/2 + log (√(2*π)/W) + log (W/u) := by
    rw [normalLoss,hφ,log_mul (mul_pos ga_pos hw').ne' hu.ne',
      log_mul ga_pos.ne' hw'.ne',log_div hs.ne' hw.ne',log_div hw.ne' hu.ne',ga,wo,
      log_inv,log_exp]
    ring
  have hlog := (log_le_log (div_pos hs hw)
    (div_le_div_of_nonneg_right (show √(2*π) ≤ 2.52 by linarith [long_sqrt_bound]) hw.le)).trans hl
  have hr := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (div_pos hw hu)) hu.le
  rw [mul_sub,mul_div_cancel₀ _ hu.ne',mul_one] at hr
  have he : hazardScale (-v) = u*normalLoss (-v) := by
    unfold u hazardScale
    ring
  rw [he,hH]
  linarith only [hr,mul_le_mul_of_nonneg_left hlog hu.le,
    mul_le_mul_of_nonneg_right hu' (sub_nonneg.mpr hh)]

theorem tail_delta_checks :
    hazardScale (-0.85) - 0.85/2 ≤ 0.82 ∧
    hazardScale (-1.7) - 1.7/2 ≤ 0.68 ∧
    hazardScale (-3) - 3/2 ≤ 0.54 ∧
    hazardScale (-4) - 4/2 ≤ 0.46 ∧
    hazardScale (-4.75) - 4.75/2 ≤ 0.421 := by
  constructor
  · apply le_trans (tail_delta (v := 0.85) (W := 0.861) (L := 1.08)
      (by norm_num) (by norm_num) (by norm_num)
      (log_ceil_cert (by norm_num) 2 3 (by decide) (by norm_num)).le (by norm_num))
    norm_num
  constructor
  · apply le_trans (tail_delta (v := 1.7) (W := 0.489) (L := 1.68)
      (by norm_num) (by norm_num) (by norm_num)
      (log_ceil_cert (by norm_num) 1 2 (by decide) (by norm_num)).le (by norm_num))
    norm_num
  constructor
  · apply le_trans (tail_delta (v := 3) (W := 0.306) (L := 2.12)
      (by norm_num) (by norm_num) (by norm_num)
      (log_ceil_cert (by norm_num) 1 3 (by decide) (by norm_num)).le (by norm_num))
    norm_num
  constructor
  · apply le_trans (tail_delta (v := 4) (W := 0.237) (L := 2.37)
      (by norm_num) (by norm_num) (by norm_num)
      (log_ceil_cert (by norm_num) 2 7 (by decide) (by norm_num)).le (by norm_num))
    norm_num
  apply le_trans (tail_delta (v := 4.75) (W := 0.2023) (L := 2.534)
    (by norm_num) (by norm_num) (by norm_num)
    (log_ceil_cert (by norm_num) 2 7 (by decide) (by norm_num)).le (by norm_num))
  norm_num

end Selection
