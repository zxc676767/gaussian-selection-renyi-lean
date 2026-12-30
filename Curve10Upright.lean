import Curve9Crest

noncomputable section
open Real Set
namespace Selection
variable {β m t k r : ℝ}

theorem curve10_hazard_tail : hazardScale (-5.5) ≤ 3.27 := by
  have hω := gaussianOmega_pos (-5.5)
  have h₁ : 5.5 ≤ gaussianOmega (-5.5) ∧ gaussianOmega (-5.5) ≤ 6.3 := by
    have hlo := millsL_pos (-5.5)
    have hhi := millsL_strict (by norm_num : (-5.5:ℝ) < 0)
    unfold millsL at hlo hhi
    constructor <;> linarith only [hlo,hhi,strong_omega_zero.2]
  have he : (16:ℝ) ≤ exp 2.85 := by
    have h := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2.7)
      (show 2.7 ≤ exp 1 by linarith [exp_one_gt_d9]) 2
    rw [← exp_nat_mul] at h
    norm_num at h
    have hu : 2.21 ≤ exp 0.85 := by
      linarith only [(profile_tiny_exp (show (0:ℝ) < 0.85 by norm_num)).1]
    have he' := mul_le_mul h hu (by norm_num) (exp_pos _).le
    rw [← exp_add] at he'
    norm_num at he'
    linarith only [he']
  have hp := gaussianPhi_mul_omega (-5.5)
  rw [strong_pdf_id] at hp
  have hl : exp (-17.975) ≤ gaussianPhi (-5.5) := by
    apply le_of_mul_le_mul_right _ hω
    rw [hp]
    have h₂ : exp (-17.975) * gaussianOmega (-5.5) ≤
        exp (-17.975) * (exp 2.85 * (gaussianOmega 0/2)) := by
      apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
      linarith only [h₁.2,strong_omega_zero.1,
        mul_le_mul_of_nonneg_right he (show 0 ≤ gaussianOmega 0/2 by
          linarith only [strong_omega_zero.1])]
    rw [← mul_assoc,← exp_add,mul_comm _ (gaussianOmega 0/2)] at h₂
    rw [show (-17.975:ℝ)+2.85 = -((-5.5:ℝ)^2)/2 by norm_num] at h₂
    exact h₂
  have hlog := log_le_log (exp_pos _) hl
  rw [log_exp] at hlog
  rw [hazardScale,normalLoss,div_le_iff₀ hω]
  linarith only [hlog,h₁.1]

theorem curve10_tilt_negative (hm : 5.9 ≤ m) (hr : 1 ≤ r)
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

set_option maxHeartbeats 1400000 in
theorem curve10_upright (hb : 0 < β) (hb0 : β ≤ 1/100)
    (hm : 5.9 ≤ m) (hf : t/2 ≤ m) (ht : m ≤ t)
    (h : β*m^2 ≤ 1.11) (hr : 1 ≤ r)
    (hk : k ≤ m^2/2 + m*hazardScale (m-t) - (log r-log (1+r)/2)) :
    β*k < log (1+β*t*m) := by
  obtain ⟨hl,hL,h8⟩ := curve10_tilt_negative hm hr ht hk
  have hm0 : 0 < m := by linarith only [hm]
  have ht0 := hm0.trans_le ht
  have hz := mul_pos (mul_pos hb ht0) hm0
  have hstep {a : ℝ} (ha : t ≤ a) : β*t*m ≤ 1/100*a^2 := by
    linarith only [mul_le_mul_of_nonneg_left (mul_le_mul ha (ht.trans ha) hm0.le
      (ht0.le.trans ha)) hb.le,mul_le_mul_of_nonneg_right hb0 (sq_nonneg a)]
  have hu : β*m ≤ 0.106 := by
    linarith only [h,hb0,mul_nonneg hb.le (sq_nonneg (m-10.5))]
  rcases le_total t 10 with h10|h10
  · have h1 : k ≤ 0.66*t*m := by
      linarith only [hl,hm,mul_le_mul_of_nonneg_left (hm.trans ht) hm0.le]
    have h2 : 0.66*(2+β*t*m) ≤ 2 := by linarith only [hstep h10]
    have h3 := curve9_segment_left (w := β*t*m) (z := β*t*m) (a := 1) (d := 0.66)
      hz (by norm_num) (by linarith) (by linarith only [h2])
    linarith only [h3,mul_le_mul_of_nonneg_left h1 hb.le]
  rcases le_total t 12 with h12|h12
  · have h1 : k ≤ 0.594*t*m := by
      linarith only [hl,hm,mul_le_mul_of_nonneg_left h10 hm0.le]
    have h2 : β*t*m ≤ 1.44 := by linarith only [hstep h12]
    linarith only [curve9_segment (d := 0.594) hz h2 (by norm_num),
      mul_le_mul_of_nonneg_left h1 hb.le]
  rcases le_total (t-m) 5.5 with hd|hd
  · have h1 : k ≤ 0.578*t*m := by
      linarith only [hl,hm,mul_le_mul_of_nonneg_left h12 hm0.le]
    have h3 : β*t*m ≤ 1.7 := by
      linarith only [h,hu,mul_le_mul_of_nonneg_left hd (mul_pos hb hm0).le]
    linarith only [curve9_segment (d := 0.578) hz h3 (by norm_num),
      mul_le_mul_of_nonneg_left h1 hb.le]
  rcases le_total (t-m) 8 with he|he
  · have h1 : k ≤ 0.55*t*m := by
      linarith only [hL hd,hm,mul_le_mul_of_nonneg_left h12 hm0.le]
    have h3 : β*t*m ≤ 1.96 := by
      linarith only [h,hu,mul_le_mul_of_nonneg_left he (mul_pos hb hm0).le]
    linarith only [curve9_segment (d := 0.55) hz h3 (by norm_num),
      mul_le_mul_of_nonneg_left h1 hb.le]
  have hm8 : 8 ≤ m := by linarith only [he,hf]
  rcases le_total t 18 with h18|h18
  · have h1 : k ≤ 0.53*t*m := by
      linarith only [h8 he,hm8,
        mul_le_mul_of_nonneg_left (show 16 ≤ t by linarith only [he,hm8]) hm0.le]
    have h2 : β*t*m ≤ 1.8 := by
      have h₁ := mul_le_mul h18 (show m ≤ 10 by linarith only [h18,he]) hm0.le (by norm_num)
      linarith only [hb0,mul_le_mul_of_nonneg_left h₁ hb.le]
    linarith only [curve9_segment (d := 0.53) hz h2 (by norm_num),
      mul_le_mul_of_nonneg_left h1 hb.le]
  have h1 : k ≤ 0.525*t*m := by
    linarith only [h8 he,hm8,mul_le_mul_of_nonneg_left h18 hm0.le]
  have h2 : β*t*m ≤ 2.22 := by
    linarith only [h,mul_le_mul_of_nonneg_left hf (mul_pos hb hm0).le]
  linarith only [curve9_segment (d := 0.525) hz h2 (by norm_num),
    mul_le_mul_of_nonneg_left h1 hb.le]

end Selection
