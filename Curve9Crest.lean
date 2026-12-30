import Curve9Flat
import Gap9Chord
import Gap8Obstruction
import Curve9Segment
import Mathlib.Data.Complex.ExponentialBounds

/-! Uniform right-endpoint score separation at a delayed failure of
the regularity inequality. Estimates use the secant sign at the
endpoint and the Gaussian concentration bound at its critical point. -/

noncomputable section
open Real Set
namespace Selection

section


theorem curve9_fade_lower {m l : ℝ} (hm : 9.4 ≤ m) (hl : m-l ≤ 0.7) (t : ℝ) :
    m*(1-millsV t) ≤ 1/32 + m/8*(millsL t-l)^2 := by
  have hm0 : 0 ≤ m := by linarith only [hm]
  rcases le_total (millsL t) (m-3.6) with h|h
  · have hs : 8 ≤ (millsL t-l)^2 := by
      linarith only [sq_nonneg (millsL t-l+2.9),h,hl]
    linarith only [mul_le_mul_of_nonneg_left hs hm0,mul_nonneg hm0 (millsV_pos t).le]
  have ht : 5 ≤ t := by
    by_contra! hbad
    have hh := millsL_strict hbad
    unfold millsL at hh h
    linarith only [h,hh,hm,gaussianOmega_strictAnti.antitone (by norm_num : (0:ℝ) ≤ 5),
      strong_omega_zero.2]
  have hq : m ≤ (millsL t)^2 := by
    linarith only [h,hm,sq_nonneg (millsL t-2)]
  have hh := mul_le_mul_of_nonneg_right hq (mul_pos (gaussianOmega_pos t) (millsL_pos t)).le
  unfold millsV
  linarith only [hh,gap8_mid_omega ht,mul_nonneg hm0 (sq_nonneg (millsL t-l))]

variable {n : ℕ} {p v : Fin n → ℝ} {α h : ℝ} {x : ℝ}

theorem curve9_flat_lower (hp : Law p) (hv : ∀ i, 0 < p i → v i ≤ 0)
    (ht : ∃ i, 0 < p i ∧ v i = 0) (hx : 0 ≤ x)
    (hm : 9.4 ≤ gaussianM p v x) (hy : 5/4 ≤ gaussianM p v x-x) :
    gaussianM p v x*(1-deriv (gaussianM p v) x) ≤ 2 := by
  let m := gaussianM p v x
  have hm0 : 0 ≤ m := by unfold m; linarith only [hm]
  obtain ⟨z,hz0,hz⟩ := gap8_mode ht hx
  obtain ⟨hle,hd⟩ := gap8_five_mode hp hv ht hx (by linarith only [hm]) hy hz0 hz
  have hs := gap8_mid_square (r:=1) (d:=0.73) (k:=0.6*m) (by norm_num) (by norm_num)
    hv hz hle (by unfold m;linarith only [hm,hd])
  have hb := hs.scale (show (0:ℝ) ≤ 1.875 by norm_num)
  have he := (((gap8_value_quad hp v x).scale m).add ((gap8_value_ell hp v x).scale (-2*m*millsL z))).add
    (gap8_value hp v x (m*((millsL z)^2+1)-2))
  have hval := fun hc => Gap8Bound.value hc hp ht hx he
  have h := hval (hb.mono (by
    intro t
    dsimp only [millsQ,m]
    linarith only [curve9_fade_lower hm hd t]))
  unfold m at h hm0
  linear_combination h + mul_nonneg hm0 (sq_nonneg (gaussianM p v x-millsL z))


theorem PriceSolution.curve9_floor (hs : PriceSolution α h p v) (ha : 1 < α)
    (hb : α-1 ≤ 1/250) (hx : 0 < x)
    (hz : secantNumerator (logGap (gaussianJ p v)) (gaussianM p v) (α-1) x = 0) :
    9.4 ≤ gaussianM p v x ∧ (5/4 ≤ gaussianM p v x-x → 13.9 ≤ gaussianM p v x) := by
  let m := gaussianM p v x
  let β := α-1
  have hm : 0 < m := gaussianM_pos hs.law v _
  have hp : 0 < β := sub_pos.mpr ha
  have hc := hs.gap8_all_critical ha hb x hx hz
  have hstep {a b : ℝ} (ha : 1/250*a^2 ≤ b)
      (hl : b ≤ β*m^2) : a ≤ m := by
    by_contra! hh
    have h₁ := mul_lt_mul_of_pos_left
      (pow_lt_pow_left₀ hh hm.le (show (2:ℕ) ≠ 0 by decide)) hp
    change β ≤ 1/250 at hb
    exact not_lt_of_ge ((mul_le_mul_of_nonneg_right hb (sq_nonneg a)).trans (ha.trans hl)) h₁
  have h3 : 4.1 ≤ m := hstep (b := 1/10) (by norm_num)
    ((hs.near_curvature hx.le).trans hc.le)
  have h9 : 9.4 ≤ m := hstep (b := 5/14) (by norm_num)
    ((hs.gap9_high hx.le h3).trans hc.le)
  refine ⟨h9,fun hd => ?_⟩
  obtain ⟨_,_,_,hv⟩ := hs.price
  have hflat := curve9_flat_lower hs.law (fun i hi => (hv i hi).1) hs.top hx.le h9 hd
  apply hstep (b := 0.78) (by norm_num)
  apply le_trans _ hc.le
  apply le_of_mul_le_mul_left _ hm
  change m*(1-deriv (gaussianM p v) x) ≤ 2 at hflat
  linarith only [hflat,h9]


end

section

variable {β m t k r : ℝ}

theorem curve9_hazard_tail : hazardScale (-8) ≤ 4.4 := by
  have hω := gaussianOmega_pos (-8)
  have h₁ : 8 ≤ gaussianOmega (-8) ∧ gaussianOmega (-8) ≤ 8.8 := by
    have hlo := millsL_pos (-8)
    have hhi := millsL_strict (by norm_num : (-8:ℝ) < 0)
    unfold millsL at hlo hhi
    constructor <;> linarith only [hlo,hhi,strong_omega_zero.2]
  have he : (23:ℝ) ≤ exp 3.2 := by
    have h := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2.7)
      (show 2.7 ≤ exp 1 by linarith [exp_one_gt_d9]) 3
    rw [← exp_nat_mul] at h
    norm_num at h
    have he' := mul_le_mul h (add_one_le_exp 0.2) (by norm_num) (exp_pos _).le
    rw [← exp_add] at he'
    norm_num at he'
    linarith only [he']
  have hp := gaussianPhi_mul_omega (-8)
  rw [strong_pdf_id] at hp
  have hl : exp (-35.2) ≤ gaussianPhi (-8) := by
    apply le_of_mul_le_mul_right _ hω
    rw [hp]
    have h₂ : exp (-35.2) * gaussianOmega (-8) ≤
        exp (-35.2) * (exp 3.2 * (gaussianOmega 0/2)) := by
      apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
      linarith only [h₁.2,strong_omega_zero.1,
        mul_le_mul_of_nonneg_right he (show 0 ≤ gaussianOmega 0/2 by
          linarith only [strong_omega_zero.1])]
    rw [← mul_assoc,← exp_add,mul_comm _ (gaussianOmega 0/2)] at h₂
    rw [show (-35.2:ℝ)+3.2 = -((-8:ℝ)^2)/2 by norm_num] at h₂
    exact h₂
  have hlog := log_le_log (exp_pos _) hl
  rw [log_exp] at hlog
  rw [hazardScale,normalLoss,div_le_iff₀ hω]
  linarith only [hlog,h₁.1]

theorem curve9_tilt_pivot (hm : 9.4 ≤ m) (hr : 1 ≤ r)
    (hk : k ≤ m^2/2 + m*hazardScale (m-t) - (log r-log (1+r)/2)) :
    k ≤ 0.5*max m t*m+0.875*m+0.35 ∧
      (8 ≤ t-m → k ≤ 0.5*t*m+0.4*m+0.35) := by
  have hm0 : 0 < m := by linarith
  have hr0 : 0 < r := by linarith
  have hh := log_le_log (by positivity : 0 < 1+r) (show 1+r ≤ 2*r by linarith)
  rw [log_mul (by norm_num) hr0.ne'] at hh
  have hg : hazardScale (m-t) ≤ (max m t-m)/2 + 7/8 := by
    rcases le_total t m with h|h
    · rw [max_eq_left h]
      linarith only [hazardScale_anti.antitone (sub_nonneg.mpr h),hazardScale_zero]
    rw [max_eq_right h]
    have h' := hazardScale_rise.monotone (sub_nonpos.mpr h)
    linarith only [h',hazardScale_zero]
  constructor
  · linarith only [hh,log_nonneg hr,log_two_lt_d9,hk,mul_le_mul_of_nonneg_left hg hm0.le]
  intro ht
  have hg' : hazardScale (m-t) ≤ (t-m)/2 + 0.4 := by
    have h' := hazardScale_rise.monotone (show m-t ≤ -8 by linarith only [ht])
    linarith only [h',curve9_hazard_tail]
  linarith only [hh,log_nonneg hr,log_two_lt_d9,hk,mul_le_mul_of_nonneg_left hg' hm0.le]

theorem curve9_upright (hb : 0 < β) (hb0 : β ≤ 1/250)
    (hm : 9.4 ≤ m) (hf : t/2 ≤ m) (ht : m ≤ t)
    (h : β*m^2 ≤ 1.11) (hl : k ≤ 0.5*t*m+0.875*m+0.35)
    (hL : 8 ≤ t-m → k ≤ 0.5*t*m+0.4*m+0.35) :
    β*k < log (1+β*t*m) := by
  have hm0 : 0 < m := by linarith only [hm]
  have ht0 := hm0.trans_le ht
  have hz := mul_pos (mul_pos hb ht0) hm0
  have hstep {a : ℝ} (ha : t ≤ a) : β*t*m ≤ 1/250*a^2 := by
    linarith only [mul_le_mul_of_nonneg_left (mul_le_mul ha (ht.trans ha) hm0.le
      (ht0.le.trans ha)) hb.le,mul_le_mul_of_nonneg_right hb0 (sq_nonneg a)]
  rcases le_total (t-m) 8 with hd|hd
  · rcases le_total t 16 with h16|h16
    · have h1 : k ≤ 0.6*t*m := by
        linarith only [hl,hm,mul_le_mul_of_nonneg_left (hm.trans ht) hm0.le]
      have h2 : 0.6*(2+β*t*m) ≤ 2 := by linarith only [hstep h16]
      have h3 := curve9_segment_left (w := β*t*m) (z := β*t*m) (a := 1) (d := 0.6)
        hz (by norm_num) (by linarith) (by linarith only [h2])
      linarith only [h3,mul_le_mul_of_nonneg_left h1 hb.le]
    have h1 : k ≤ 0.56*t*m := by
      linarith only [hl,hm,mul_le_mul_of_nonneg_left h16 hm0.le]
    have h2 : β*m ≤ 0.067 := by
      linarith only [h,hb0,mul_nonneg hb.le (sq_nonneg (m-16.6))]
    have h3 : β*t*m ≤ 1.65 := by
      linarith only [h,h2,mul_le_mul_of_nonneg_left hd (mul_pos hb hm0).le]
    linarith only [curve9_segment (d := 0.56) hz h3 (by norm_num),
      mul_le_mul_of_nonneg_left h1 hb.le]
  rcases le_total t 22 with h22|h22
  · have h1 : k ≤ 0.53*t*m := by
      linarith only [hL hd,hm,
        mul_le_mul_of_nonneg_left (show 17 ≤ t by linarith only [hd,hm]) hm0.le]
    have h2 : β*t*m ≤ 1.94 := by linarith only [hstep h22]
    linarith only [curve9_segment (d := 0.53) hz h2 (by norm_num),
      mul_le_mul_of_nonneg_left h1 hb.le]
  have h1 : k ≤ 0.521*t*m := by
    linarith only [hL hd,hm,mul_le_mul_of_nonneg_left h22 hm0.le]
  have h2 : β*t*m ≤ 2.22 := by
    linarith only [h,mul_le_mul_of_nonneg_left hf (mul_pos hb hm0).le]
  linarith only [curve9_segment (d := 0.521) hz h2 (by norm_num),
    mul_le_mul_of_nonneg_left h1 hb.le]


end

section

variable {β m t d k r : ℝ}

theorem curve9_log_ridge (hm : 13.9 ≤ m) (hd : 0 ≤ d)
    (he : r * gaussianOmega d = m) (hr : 1 ≤ r) :
    d^2/4 + 0.65 ≤ log r-log (1+r)/2 := by
  have hphi : 1/2 ≤ gaussianPhi d := by
    rw [← short_phi_zero]
    exact gaussianPhi_mono hd
  have hh := gaussianPhi_mul_omega d
  rw [strong_pdf_id] at hh
  have hw : gaussianOmega d ≤ exp (-(d^2)/2) := by
    linarith only [hh,mul_le_mul_of_nonneg_right hphi (gaussianOmega_pos d).le,
      mul_lt_mul_of_pos_right strong_omega_zero.2 (exp_pos (-(d^2)/2)),exp_pos (-(d^2)/2)]
  have hr0 : 0 < r := by linarith
  have hl : d^2/2+2 ≤ log r := by
    rw [le_log_iff_exp_le hr0]
    apply le_of_mul_le_mul_right _ (exp_pos (-(d^2)/2))
    rw [← exp_add,show d^2/2+2+ -(d^2)/2 = 2 by ring]
    have h2 := pow_le_pow_left₀ (exp_pos 1).le (show exp 1 ≤ 3 by linarith [exp_one_lt_d9]) 2
    rw [← exp_nat_mul] at h2
    norm_num at h2
    linarith only [h2,hm,he,mul_le_mul_of_nonneg_left hw hr0.le]
  have h := log_le_log (by positivity : 0 < 1+r) (show 1+r ≤ 2*r by linarith)
  rw [log_mul (by norm_num) hr0.ne'] at h
  linarith only [hl,h,log_two_lt_d9]

theorem curve9_positive_tail {c : ℝ} (hc : 0 < c) (hd : m ≤ c*(m-t)) :
    m*hazardScale (m-t) ≤ c := by
  rw [hazardScale,← mul_div_assoc,div_le_iff₀ (gaussianOmega_pos _)]
  have h₁ : m ≤ c*millsL (m-t) := by
    unfold millsL
    linarith only [hd,mul_pos hc (gaussianOmega_pos (m-t))]
  linarith only [mul_le_mul_of_nonneg_right h₁ (normalLoss_pos (m-t)).le,
    mul_lt_mul_of_pos_left (mills_loss_strict (m-t)) hc]

set_option maxHeartbeats 1200000 in
theorem curve9_down (hb : 0 < β) (hb0 : β ≤ 1/250)
    (hm : 9.4 ≤ m) (ht : t ≤ m) (hd : m-t ≤ 5)
    (hf : 5/4 ≤ m-t → 13.9 ≤ m)
    (he : r * gaussianOmega (m-t) = m) (hr : 1 ≤ r)
    (h : β*m^2 ≤ 1.11)
    (hk : k ≤ m^2/2 + m*hazardScale (m-t) - (log r-log (1+r)/2))
    (hl : k ≤ 0.5*m*m+0.875*m+0.35) :
    β*k < log (1+β*t*m) := by
  have hm0 : 0 < m := by linarith only [hm]
  have h1 {a : ℝ} (ha : m ≤ a) : β*m^2 ≤ 1/250*a^2 := by
    linarith only [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hm0.le ha 2) hb.le,
      mul_le_mul_of_nonneg_right hb0 (sq_nonneg a)]
  have h2 {a b : ℝ} (ha : 0 < a) (hta : a*m ≤ t)
      (hlog : b*(2+a*(β*m^2)) ≤ 2*a) (hk' : k ≤ b*m^2) : β*k < log (1+β*t*m) := by
    have h3 := curve9_segment_left (w := β*m^2) (z := β*t*m) (a := a) (d := b)
      (by positivity) ha (by linarith only [mul_le_mul_of_nonneg_left hta (mul_pos hb hm0).le]) hlog
    linarith only [h3,mul_le_mul_of_nonneg_left hk' hb.le]
  rcases le_total (0.83*m) t with htm|htm
  · rcases le_total m 14 with h14|h14
    · exact h2 (b := 0.6) (by norm_num) htm (by linarith only [h1 h14])
        (by linarith only [hl,hm,mul_le_mul_of_nonneg_left hm hm0.le])
    exact h2 (b := 0.565) (by norm_num) htm (by linarith only [h])
        (by linarith only [hl,h14,mul_le_mul_of_nonneg_left h14 hm0.le])
  have hm' := hf (by linarith only [hm,htm])
  have hh : 193 ≤ m^2 := by
    linarith only [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 13.9) hm' 2]
  have hlog := curve9_log_ridge hm' (sub_nonneg.mpr ht) he hr
  rcases le_total (0.74*m) t with h74|h74
  · have h3 : 0.17*m ≤ m-t := by linarith only [htm]
    have h4 := curve9_positive_tail (c := 6) (m := m) (t := t) (by norm_num)
      (by linarith only [htm,hm])
    exact h2 (b := 0.522) (by norm_num) h74 (by linarith only [h])
        (by linarith only [h4,hh,hk,hlog,pow_le_pow_left₀ (by positivity) h3 2])
  rcases le_total (0.7*m) t with h7|h7
  · have h3 : 0.26*m ≤ m-t := by linarith only [h74]
    have h4 := curve9_positive_tail (c := 3.9) (m := m) (t := t) (by norm_num)
      (by linarith only [h74,hm])
    exact h2 (b := 0.502) (by norm_num) h7 (by linarith only [h])
        (by linarith only [h4,hh,hk,hlog,pow_le_pow_left₀ (by positivity) h3 2])
  have h3 : 0.3*m ≤ m-t := by linarith only [h7]
  have h4 := curve9_positive_tail (c := 3.34) (m := m) (t := t) (by norm_num)
    (by linarith only [h7,hm])
  have h5 : k ≤ 0.493*m^2 := by
    linarith only [h4,hh,hk,hlog,pow_le_pow_left₀ (by positivity) h3 2]
  rcases le_total m 15 with h15|h15
  · exact h2 (a := 0.64) (by norm_num) (by linarith only [hm',hd])
      (by linarith only [h1 h15]) h5
  rcases le_total m 16 with h16|h16
  · exact h2 (a := 0.666) (by norm_num) (by linarith only [h15,hd])
      (by linarith only [h1 h16]) h5
  exact h2 (a := 0.687) (by norm_num) (by linarith only [h16,hd])
    (by linarith only [h]) h5


end

section

variable {n : ℕ} {u c : Fin n → ℝ} {α h T η x y : ℝ} {i j k : Fin n}

theorem PriceSolution.curve9_peak (hs : PriceSolution α h u c)
    (ha : 1 < α) (hb0 : α-1 ≤ 1/250)
    (hx : 0 < x) (hy : x < y)
    (heq : gapSecant (logGap (gaussianJ u c)) (α-1) x =
      gapSecant (logGap (gaussianJ u c)) (α-1) y)
    (hd : gaussianM u c y-y ≤ 5) :
    1.11 < (α-1)*(gaussianM u c y)^2 := by
  let m := gaussianM u c y
  let β := α-1
  have hb : 0 < β := sub_pos.mpr ha
  obtain ⟨t,ht,hz⟩ := localCut_zero (fun t _ => gaussianLogGap_deriv hs.law c t) hx hy heq
  obtain ⟨h9,h13⟩ := hs.curve9_floor ha hb0 (hx.trans ht.1) hz
  have htm : gaussianM u c t < m := gaussianM_increasing hs.law c ht.2
  have hm : 9.4 ≤ m := h9.trans htm.le
  have hf : 5/4 ≤ m-y → 13.9 ≤ m := by
    intro h₁
    have h₂ : m-y < gaussianM u c t-t := gaussianM_difference hs.law c ht.2
    exact (h13 (h₁.trans h₂.le)).trans htm.le
  change m-y ≤ 5 at hd
  let r := m/gaussianOmega (m-y)
  have he : r*gaussianOmega (m-y)=m := div_mul_cancel₀ _ (gaussianOmega_pos _).ne'
  obtain ⟨_,_,_,hv⟩ := hs.price
  obtain ⟨hr,hk⟩ := tilt_power_bound hs.law (fun i hi => (hv i hi).1)
    hs.top (x := y) (by linarith only [hm,hd]) rfl he
  have ⟨hl,hL⟩ := curve9_tilt_pivot hm hr hk
  by_contra! h
  change β*m^2 ≤ 1.11 at h
  have hlt : β*logGap (gaussianJ u c) y < log (1+β*y*m) := by
    rcases le_total m y with hmy|hmy
    · rw [max_eq_right hmy] at hl
      exact curve9_upright hb hb0 hm (hs.half_gap _) hmy h hl hL
    rw [max_eq_left hmy] at hl
    exact curve9_down hb hb0 hm hmy hd hf he hr h hk hl
  have hz' := (single_secant_pair
    (fun t _ => gaussianLogGap_deriv hs.law c t)
    (fun t _ => ((gaussianM_smooth hs.law c).1 t).hasDerivAt)
    (hs.gap8_all_critical ha hb0) hb hx hy heq).2
  unfold secantNumerator at hz'
  rw [neg_mul,exp_neg,inv_mul_eq_div,sub_neg,div_lt_iff₀ (exp_pos _),one_mul] at hz'
  have hl' := exp_lt_exp.mpr hlt
  have hy0 := hx.trans hy
  have hm0 : 0 < m := by linarith only [hm]
  rw [exp_log (show 0 < 1+β*y*m by positivity)] at hl'
  exact not_lt_of_ge hz'.le hl'

variable [NeZero n]

theorem PriceSolution.curve9_ceiling (hs : PriceSolution α h u c)
    (ha : 1 < α) (hb : α-1 ≤ 1/250)
    (hj : 0 < u j) (hjk : u j < u k) (hki : u k < u i)
    (hm : ∀ l, 0 < u l → l ≠ i → l ≠ j → u l = u k)
    (hmin : IsLocalMinOn gaussianWidth
      {r | Law r ∧ entropy α r = h ∧ positiveSupport r = positiveSupport u} u)
    (h3 : 2 < (positiveMasses u).card) :
    gaussianM u c (-c j)-(-c j) ≤ 5 := by
  obtain ⟨l,hl,s,hsi,hfail,_⟩ := hs.gap8_min_obstruction ha hb hmin h3
  have hs' : s < -c j := by
    by_cases he : l = j
    · exact he ▸ hsi.2
    have hlt : u j < u l := by
      by_cases h : l = i
      · rw [h]; exact hjk.trans hki
      rw [hm l hl h he]
      exact hjk
    exact hsi.2.trans (neg_lt_neg (hs.ordered ha hj hlt))
  have ht : gaussianM u c (-c j)-(-c j) < gaussianM u c s-s := gaussianM_difference hs.law c hs'
  by_contra! h
  have hmi : 5 ≤ gaussianM u c s := by linarith only [ht,hsi.1,h]
  have hd : 5/4 ≤ gaussianM u c s-s := by linarith only [ht,h]
  obtain ⟨_,_,_,hf⟩ := hs.price
  have hv := gap8_five hs.law (fun l hl => (hf l hl).1) hs.top hsi.1.le hmi hd
  unfold regMargin at hfail
  linarith only [hv,hfail,sq_nonneg ((α-1)*(gaussianM u c s)^2-deriv (gaussianM u c) s)]


end

end Selection
