import Curve10RefAffine
import Curve10Upright
noncomputable section
open Real Set
namespace Selection
variable {β m t k r : ℝ}

theorem curve10_ref_tilt (hm : 5 ≤ m) (hr : 1 ≤ r)
    (ht : m ≤ t)
    (hk : k ≤ m^2/2 + m*hazardScale (m-t) - (log r-log (1+r)/2)) :
    k ≤ 0.5*t*m+0.875*m+0.35 ∧
      (5.5 ≤ t-m → k ≤ 0.5*t*m+0.52*m+0.35) ∧
      (8 ≤ t-m → k ≤ 0.5*t*m+0.4*m+0.35) := by
  have hm0 : 0 < m := by linarith
  have hr0 : 0 < r := by linarith
  have hh := log_le_log (by positivity : 0 < 1+r) (show 1+r ≤ 2*r by linarith)
  rw [log_mul (by norm_num) hr0.ne'] at hh
  have hstep {a : ℝ} (ha : hazardScale (m-t) ≤ (t-m)/2+a) :
      k ≤ 0.5*t*m+a*m+0.35 := by
    linarith only [hh,log_nonneg hr,log_two_lt_d9,hk,mul_le_mul_of_nonneg_left ha hm0.le]
  refine ⟨hstep ?_,fun ht' => hstep ?_,fun ht' => hstep ?_⟩
  · have h' := hazardScale_rise.monotone (sub_nonpos.mpr ht)
    linarith only [h',hazardScale_zero]
  · have h' := hazardScale_rise.monotone (show m-t ≤ -5.5 by linarith only [ht'])
    linarith only [h',curve10_hazard_tail]
  have h' := hazardScale_rise.monotone (show m-t ≤ -8 by linarith only [ht'])
  linarith only [h',curve9_hazard_tail]

set_option maxHeartbeats 1600000 in
theorem curve10_ref_upright (hb : 0 < β) (hb0 : β ≤ 1/70)
    (hm : 5 ≤ m) (hf : t/2 ≤ m) (ht : m ≤ t)
    (h : β*m^2 ≤ 1.11) (hr : 1 ≤ r)
    (hk : k ≤ m^2/2 + m*hazardScale (m-t) - (log r-log (1+r)/2)) :
    β*k < log (1+β*t*m) := by
  obtain ⟨hl,hL,h8⟩ := curve10_ref_tilt hm hr ht hk
  have hm0 : 0 < m := by linarith only [hm]
  have ht0 := hm0.trans_le ht
  have hz := mul_pos (mul_pos hb ht0) hm0
  have hu : β*m ≤ 0.126 := by
    linarith only [h,hb0,mul_nonneg hb.le (sq_nonneg (m-8.82))]
  have hstep {a : ℝ} (ha : t ≤ a) : β*t*m ≤ 0.126*a := by
    linarith only [ha,mul_le_mul_of_nonneg_right hu ht0.le]
  have hc {d : ℝ} (hd : k ≤ d*t*m) (he : d*(2.02+0.92*(β*t*m)) ≤ 2) :
      β*k < log (1+β*t*m) := by
    apply lt_of_le_of_lt _ (curve10_ref_log hz)
    rw [le_div_iff₀ (by positivity)]
    linear_combination (β*(2.02+0.92*(β*t*m)))*hd + (β*t*m)*he
  rcases le_total t 7.5 with h₁|h₁
  · have h1 : k ≤ 0.7*t*m := by
      linarith only [hl,hm,mul_le_mul_of_nonneg_left (hm.trans ht) hm0.le]
    have h2 := mul_le_mul h₁ (ht.trans h₁) hm0.le (by norm_num)
    exact hc h1 (by linarith only [hb0,mul_le_mul_of_nonneg_left h2 hb.le])
  rcases le_total t 9.5 with h₂|h₂
  · have h1 : k ≤ 0.63*t*m := by
      linarith only [hl,hm,mul_le_mul_of_nonneg_left h₁ hm0.le]
    exact hc h1 (by linarith only [hstep h₂])
  rcases le_total t 11.5 with h3|h3
  · have h1 : k ≤ 0.6*t*m := by
      linarith only [hl,hm,mul_le_mul_of_nonneg_left h₂ hm0.le]
    linarith only [curve9_segment (d := 0.6) hz (hstep h3) (by norm_num),
      mul_le_mul_of_nonneg_left h1 hb.le]
  rcases le_total t 13 with h4|h4
  · have h1 : k ≤ 0.584*t*m := by
      linarith only [hl,hm,mul_le_mul_of_nonneg_left h3 hm0.le]
    linarith only [curve9_segment (d := 0.584) hz (hstep h4) (by norm_num),
      mul_le_mul_of_nonneg_left h1 hb.le]
  rcases le_total t 14 with h5|h5
  · have h1 : k ≤ 0.573*t*m := by
      linarith only [hl,hm,mul_le_mul_of_nonneg_left h4 hm0.le]
    linarith only [curve9_segment (d := 0.573) hz (hstep h5) (by norm_num),
      mul_le_mul_of_nonneg_left h1 hb.le]
  rcases le_total (t-m) 5.5 with hd|hd
  · have h1 : k ≤ 0.568*t*m := by
      linarith only [hl,hm,mul_le_mul_of_nonneg_left h5 hm0.le]
    have h2 : β*t*m ≤ 1.803 := by
      linarith only [h,hu,mul_le_mul_of_nonneg_left hd (mul_pos hb hm0).le]
    linarith only [curve9_segment (d := 0.568) hz h2 (by norm_num),
      mul_le_mul_of_nonneg_left h1 hb.le]
  rcases le_total t 15.8 with h6|h6
  · have h1 : k ≤ 0.543*t*m := by
      linarith only [hL hd,hm,mul_le_mul_of_nonneg_left h5 hm0.le]
    linarith only [curve9_segment (d := 0.543) hz (hstep h6) (by norm_num),
      mul_le_mul_of_nonneg_left h1 hb.le]
  rcases le_total t 16.5 with h7|h7
  · have h1 : k ≤ 0.538*t*m := by
      linarith only [hL hd,hm,mul_le_mul_of_nonneg_left h6 hm0.le]
    linarith only [curve9_segment (d := 0.538) hz (hstep h7) (by norm_num),
      mul_le_mul_of_nonneg_left h1 hb.le]
  rcases le_total (t-m) 8 with he|he
  · have h1 : k ≤ 0.536*t*m := by
      linarith only [hL hd,hm,mul_le_mul_of_nonneg_left h7 hm0.le]
    have h2 : β*t*m ≤ 2.118 := by
      linarith only [h,hu,mul_le_mul_of_nonneg_left he (mul_pos hb hm0).le]
    linarith only [curve9_segment (d := 0.536) hz h2 (by norm_num),
      mul_le_mul_of_nonneg_left h1 hb.le]
  have hm8 : 8 ≤ m := by linarith only [he,hf]
  rcases le_total t 17.3 with h17|h17
  · have h1 : k ≤ 0.527*t*m := by
      linarith only [h8 he,hm8,mul_le_mul_of_nonneg_left h7 hm0.le]
    linarith only [curve9_segment (d := 0.527) hz (hstep h17) (by norm_num),
      mul_le_mul_of_nonneg_left h1 hb.le]
  rcases le_total t 17.55 with h18|h18
  · have h1 : k ≤ 0.526*t*m := by
      linarith only [h8 he,hm8,mul_le_mul_of_nonneg_left h17 hm0.le]
    linarith only [curve9_segment (d := 0.526) hz (hstep h18) (by norm_num),
      mul_le_mul_of_nonneg_left h1 hb.le]
  have h1 : k ≤ 0.5253*t*m := by
    linarith only [h8 he,hm8,mul_le_mul_of_nonneg_left h18 hm0.le]
  have h2 : β*t*m ≤ 2.22 := by
    linarith only [h,mul_le_mul_of_nonneg_left hf (mul_pos hb hm0).le]
  linarith only [curve9_segment (d := 0.5253) hz h2 (by norm_num),
    mul_le_mul_of_nonneg_left h1 hb.le]

end Selection
