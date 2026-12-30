import Short9Credit

/-! Iteration of the normalized chord estimate and a barrier at score 15/4. -/
noncomputable section
open Real MeasureTheory Set Filter ProbabilityTheory
open scoped Topology
namespace Selection


theorem short9_amp_drop : 1.5*0.87 ≤ gaussianOmega (-3.28)-gaussianOmega (-1.78) := by
  have hl : 3.54 ≤ gaussianOmega (-3.28) := by
    by_contra! hbad
    have h := millsQ_pos (-3.28)
    unfold millsQ millsV at h
    have hu : millsL (-3.28) ≤ 0.26 := by unfold millsL; linarith only [hbad]
    linarith only [h,pow_le_pow_left₀ (millsL_pos _).le hu 2,
      mul_le_mul hu hbad.le (gaussianOmega_pos _).le (by norm_num)]
  have hu : gaussianOmega (-1.78) ≤ 2.23 := by
    by_contra! hbad
    have h := millsV_pos (-1.78)
    unfold millsV at h
    have h' : 0.45 ≤ millsL (-1.78) := by unfold millsL; linarith only [hbad]
    linarith only [h,mul_le_mul h' hbad.le (by norm_num) (millsL_pos _).le]
  linarith only [hl,hu]

theorem short9_amp_chord {z w : ℝ} (hz : 3.57 ≤ millsL z) (he : millsL z = gaussianOmega w) :
    1.5*0.96 ≤ millsL z-millsL (z-1.5) ∧
    1.5*0.87 ≤ gaussianOmega w-gaussianOmega (w+1.5) := by
  constructor
  · have hz3 : 3.5 ≤ z := by
      by_contra! hbad
      have hl := millsL_strict hbad
      unfold millsL at hl hz
      linarith only [hl,hz,moment_short_two,gaussianOmega_strictAnti.antitone (show (2:ℝ) ≤ 3.5 by norm_num)]
    have hw := gaussianOmega_strictAnti.antitone (show 2 ≤ z-1.5 by linarith)
    unfold millsL
    linarith only [hw,moment_short_two,gaussianOmega_pos z]
  have hw : w ≤ -3.28 := by
    have hv := millsV_pos w
    unfold millsV at hv
    have hl := mul_le_mul_of_nonneg_left (hz.trans_eq he) (millsL_pos w).le
    have hh : millsL w ≤ 0.29 := by linarith only [hv,hl]
    unfold millsL at hh
    linarith only [hh,hz,he]
  have hi := near_omega_inc (show (0:ℝ) ≤ 1.5 by norm_num) hw
  dsimp only at hi
  rw [show (-3.28:ℝ)+1.5 = -1.78 by norm_num] at hi
  linarith only [hi,short9_amp_drop]

theorem short9_mid_drop : 1.5*0.75 ≤ gaussianOmega (-2.4)-gaussianOmega (-0.9) := by
  have hl : 2.72 ≤ gaussianOmega (-2.4) := by
    by_contra! hbad
    have h := millsQ_pos (-2.4)
    unfold millsQ millsV at h
    have hu : millsL (-2.4) ≤ 0.32 := by unfold millsL; linarith only [hbad]
    linarith only [h,pow_le_pow_left₀ (millsL_pos _).le hu 2,
      mul_le_mul hu hbad.le (gaussianOmega_pos _).le (by norm_num)]
  have hu : gaussianOmega (-0.9) ≤ 1.55 := by
    by_contra! hbad
    have h := millsV_pos (-0.9)
    unfold millsV at h
    have h' : 0.65 ≤ millsL (-0.9) := by unfold millsL; linarith only [hbad]
    linarith only [h,mul_le_mul h' hbad.le (by norm_num) (millsL_pos _).le]
  linarith only [hl,hu]

theorem short9_mid_chord {z w : ℝ} (hz : 2.85 ≤ millsL z) (he : millsL z = gaussianOmega w) :
    1.5*0.8 ≤ millsL z-millsL (z-1.5) ∧
    1.5*0.75 ≤ gaussianOmega w-gaussianOmega (w+1.5) := by
  constructor
  · have hz3 : 2.5 ≤ z := by
      by_contra! hbad
      have hl := millsL_strict hbad
      unfold millsL at hl hz
      linarith only [hl,hz,moment_short_two,gaussianOmega_strictAnti.antitone (show (2:ℝ) ≤ 2.5 by norm_num)]
    have hw := gaussianOmega_strictAnti.antitone (show 1 ≤ z-1.5 by linarith)
    unfold millsL
    linarith only [hw,moment_short_one,gaussianOmega_pos z]
  have hw : w ≤ -2.4 := by
    have hv := millsV_pos w
    unfold millsV at hv
    have hl := mul_le_mul_of_nonneg_left (hz.trans_eq he) (millsL_pos w).le
    have hh : millsL w ≤ 0.4 := by linarith only [hv,hl]
    unfold millsL at hh
    linarith only [hh,hz,he]
  have hi := near_omega_inc (show (0:ℝ) ≤ 1.5 by norm_num) hw
  dsimp only at hi
  rw [show (-2.4:ℝ)+1.5 = -0.9 by norm_num] at hi
  linarith only [hi,short9_mid_drop]

variable {n : ℕ} {p v : Fin n → ℝ} {α h : ℝ}

set_option maxHeartbeats 1200000 in
theorem PriceSolution.short9_amp_force (hs : PriceSolution α h p v)
    (hr : α-1 ≤ 1/37) {t : ℝ} (ht : 0 ≤ t)
    (he : deriv (gaussianM p v) t ≤ (α-1)*(gaussianM p v t)^2) :
    3.75 < gaussianM p v t := by
  obtain ⟨_,_,_,hv⟩ := hs.price
  obtain ⟨s,hy,_,hm,hd⟩ := near_match_one hs.law (fun i hi => (hv i hi).1) hs.top t
  obtain ⟨z,hz,hz'⟩ := near_mode (ht.trans hy)
  have hu := hd.trans (he.trans (mul_le_mul_of_nonneg_right hr (sq_nonneg (gaussianM p v t))))
  have hf : deriv (gaussianM (nearUniform 1) 0) s -
      (gaussianM (nearUniform 1) 0 s - millsL z)^2 ≤ (millsL z)^2/36 := by
    rw [hm]
    linarith only [hu,sq_nonneg (36*gaussianM p v t-37*millsL z)]
  have hp := millsL_pos z
  have h0 := short9_stein (fun r => near_stein_point s z r hz hz')
  have hl1 : 1.5 ≤ millsL z := by
    by_contra! h
    linarith only [h0,hf,pow_le_pow_left₀ hp.le h.le 2]
  have h1 := short9_stein (fun r => gap9_stein_point (c := 0.45) (d := 0.45)
    (C := 7) (K := 1.5) (by norm_num) (by norm_num) (by norm_num)
    (fun {_ _} h he => gap9_low_chord h he) s z r hl1 hz')
  have hl2 : 2.14 ≤ millsL z := by
    by_contra! h
    linarith only [h1,hf,pow_le_pow_left₀ hp.le h.le 2]
  have h2 := short9_stein (fun r => gap8_stein_point s z r hl2 hz')
  have hl3 : 2.85 ≤ millsL z := by
    by_contra! h
    linarith only [h2,hf,pow_le_pow_left₀ hp.le h.le 2]
  have h3 := short9_stein (fun r => gap9_stein_point (c := 0.8) (d := 0.75)
    (C := 3.2) (K := 2.85) (by norm_num) (by norm_num) (by norm_num)
    (fun {_ _} h he => short9_mid_chord h he) s z r hl3 hz')
  have hl4 : 3.1 ≤ millsL z := by
    by_contra! h
    linarith only [h3,hf,pow_le_pow_left₀ hp.le h.le 2]
  have h4 := short9_stein (fun r => gap9_stein_point (c := 0.9) (d := 0.82)
    (C := 2.8) (K := 3.1) (by norm_num) (by norm_num) (by norm_num)
    (fun {_ _} h he => gap9_high_chord h he) s z r hl4 hz')
  have hl5 : 3.57 ≤ millsL z := by
    by_contra! h
    linarith only [h4,hf,pow_le_pow_left₀ hp.le h.le 2]
  have h5 := short9_stein (fun r => gap9_stein_point (c := 0.96) (d := 0.87)
    (C := 2.62) (K := 3.57) (by norm_num) (by norm_num) (by norm_num)
    (fun {_ _} h he => short9_amp_chord h he) s z r hl5 hz')
  rw [hm] at h5
  have hm' := gaussianM_pos hs.law v t
  by_contra! h
  linarith only [h5,hu,sq_nonneg (gaussianM p v t-millsL z),pow_le_pow_left₀ hm'.le h 2]


theorem PriceSolution.short9_amp_slope (hs : PriceSolution α h p v)
    {t : ℝ} (ht : 0 ≤ t) (hm : 3.75 ≤ gaussianM p v t) :
    5/14 ≤ deriv (gaussianM p v) t := by
  obtain ⟨_,_,_,hv⟩ := hs.price
  obtain ⟨s,hy,_,he,hd⟩ := near_match_one hs.law (fun i hi => (hv i hi).1) hs.top t
  obtain ⟨z,hz,hz'⟩ := near_mode (ht.trans hy)
  by_contra! h
  have hl : 3.1 ≤ millsL z := by
    by_contra! hn
    have h0 := short9_stein (fun r => near_stein_point s z r hz hz')
    rw [he] at h0
    have hh : 0.65 ≤ gaussianM p v t - millsL z := by linarith only [hm,hn]
    linarith only [h0,hd,h,pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 0.65) hh 2]
  have h0 := short9_stein (fun r => gap9_stein_point (c := 0.9) (d := 0.82)
    (C := 2.8) (K := 3.1) (by norm_num) (by norm_num) (by norm_num)
    (fun {_ _} h he => gap9_high_chord h he) s z r hl hz')
  rw [he] at h0
  linarith only [h0,hd,h,sq_nonneg (gaussianM p v t-millsL z)]

theorem PriceSolution.short9_amp_barrier (hs : PriceSolution α h p v)
    (hm : 3.75 ≤ gaussianM p v 0) {t : ℝ} (ht : 0 < t)
    (hu : gaussianM p v t ≤ 5) :
    1.25 ≤ gaussianM p v t-t := by
  have h (s : ℝ) := ((gaussianM_smooth hs.law v).1 s).hasDerivAt
  obtain ⟨z,hz,he⟩ := exists_hasDerivAt_eq_slope (gaussianM p v) (deriv (gaussianM p v)) ht
    (fun s _ => (h s).continuousAt.continuousWithinAt) (fun s _ => h s)
  have hh := hs.short9_amp_slope hz.1.le (hm.trans (gaussianM_increasing hs.law v hz.1).le)
  rw [he,sub_zero,le_div_iff₀ ht] at hh
  linarith only [hh,hm,hu]


theorem short9_amp_credit {y m r : ℝ} (hm : 3.75 ≤ m) (hr : 1 ≤ r)
    (hy : 0 ≤ y) (hu : y ≤ 5/4) (he : r*gaussianOmega y=m) :
    1.27 - 0.75*(5/4-y) ≤ log r - log (1+r)/2 := by
  have hp : 0 < r := by linarith
  have h1 : 16*gaussianOmega (5/4) ≤ r*gaussianOmega y := by linarith [positive_end.1]
  have h2 := log_le_log (mul_pos (by norm_num) (gaussianOmega_pos _)) h1
  rw [log_mul (by norm_num) (gaussianOmega_pos _).ne',
    log_mul hp.ne' (gaussianOmega_pos _).ne'] at h2
  have h3 : 2.76 < log 16 := by
    rw [show (16:ℝ) = 2^4 by norm_num,log_pow]
    norm_num
    linarith only [log_two_gt_d9]
  have h4 : gaussianOmega y ≤ 0.8 := by
    linarith [gaussianOmega_strictAnti.antitone hy,strong_omega_zero.2]
  have h5 : (1+r)/r ≤ 1.22 := by
    rw [div_le_iff₀ hp]
    linarith [mul_le_mul_of_nonneg_left h4 hp.le]
  have h6 := log_le_sub_one_of_pos (show 0 < (1+r)/r by positivity)
  rw [log_div (by positivity) hp.ne'] at h6
  linarith only [h2,h3,h5,h6,tail_log_omega hu]

section Pade
/-! Rational form of the long-gap test below score five. -/
variable {β m x r : ℝ}

def short9AmpPade (w : ℝ) := 74*w/(74+w)

theorem short9_amp_pade (hb : 0 < β) (hu : β ≤ 1/37) (hw : 0 < x) :
    short9AmpPade x < log (1+β*x)/β := by
  rw [lt_div_iff₀ hb]
  apply lt_of_le_of_lt _ (localCut_log (mul_pos hb hw))
  rw [short9AmpPade,div_mul_eq_mul_div,div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right hu (show 0 ≤ β*x^2 by positivity)]

set_option maxHeartbeats 700000 in
theorem short9_amp_negative (hm : 3.75 ≤ m) (hu : m ≤ 5) (hx : m ≤ x) (he : x/2 ≤ m)
    (hr : 1 ≤ r) :
    m^2/2 + m*hazardScale (m-x) - (log r - log (1+r)/2) ≤ short9AmpPade (m*x) := by
  have hp : 0 < m := by linarith
  have ht : 0 < x := hp.trans_le hx
  have hf : 0 < r := by linarith
  have hh := log_le_log (by positivity : 0 < 1+r) (show 1+r ≤ 2*r by linarith)
  rw [log_mul (by norm_num) hf.ne'] at hh
  have hb : -(log r - log (1+r)/2) ≤ 0.35 := by linarith [log_two_lt_d9,log_nonneg hr]
  have hzeta := hazardScale_bound (m-x)
  rw [neg_sub,max_eq_left (sub_nonneg.mpr hx)] at hzeta
  let z := m*(x-m)
  have hz : 0 ≤ z := mul_nonneg hp.le (sub_nonneg.mpr hx)
  have hz' : z ≤ m^2 := by
    unfold z
    linarith only [mul_le_mul_of_nonneg_left he hp.le]
  let y := m^2/2+0.875*m+0.35
  apply le_trans (b := y+z/2)
  · unfold y z
    linarith only [hb,mul_le_mul_of_nonneg_left hzeta hp.le]
  have h1 : y*(74+m^2) ≤ 74*m^2 := by
    have h2 : m^2 ≤ 25 := by linarith only [pow_le_pow_left₀ hp.le hu 2]
    unfold y
    linarith only [mul_le_mul_of_nonneg_right h2 (sq_nonneg m),
      mul_le_mul_of_nonneg_right hu (sq_nonneg m),hm,sq_nonneg (m-3.75)]
  have h2 : (y+m^2/2)*(74+2*m^2) ≤ 74*(2*m^2) := by
    have h0 := sub_nonneg.mpr hu
    have h3 : 5-m ≤ 1.25 := by linarith only [hm]
    unfold y
    linarith only [h0,mul_le_mul_of_nonneg_right h3 h0,
      mul_le_mul_of_nonneg_right h3 (pow_nonneg h0 3),pow_nonneg h0 3]
  rw [short9AmpPade,le_div_iff₀ (by positivity),
    show m*x = m^2+z by unfold z;ring]
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hp)
  linear_combination mul_le_mul_of_nonneg_left h1 (sub_nonneg.mpr hz') +
    mul_le_mul_of_nonneg_left h2 hz + (1/2)*mul_nonneg (sq_nonneg m)
      (mul_nonneg hz (sub_nonneg.mpr hz'))

theorem short9_amp_endpoint (hm : 3.75 ≤ m) (hu : m ≤ 5) :
    m^2/2+0.56*m-1.27 ≤ short9AmpPade (m*(m-5/4)) := by
  have h0 := sub_nonneg.mpr hm
  have h1 : m-3.75 ≤ 1.25 := by linarith only [hu]
  have ht : 0 < m-5/4 := by linarith only [hm]
  have hp : 0 < m := by linarith only [hm]
  rw [short9AmpPade,le_div_iff₀ (by positivity)]
  linarith only [pow_le_pow_left₀ h0 h1 2,pow_le_pow_left₀ h0 h1 3,
    pow_le_pow_left₀ h0 h1 4,sq_nonneg (m-3.75),h0,
    mul_le_mul_of_nonneg_left h1 h0,mul_le_mul_of_nonneg_left h1 (sq_nonneg (m-3.75)),
    mul_le_mul_of_nonneg_left h1 (pow_nonneg h0 3)]

theorem short9_amp_move {u w : ℝ} (hu : 0 ≤ u) (h : u ≤ w) (hw : w ≤ 25) :
    short9AmpPade u+0.55*(w-u) ≤ short9AmpPade w := by
  have ha := hu.trans h
  rw [short9AmpPade,short9AmpPade,le_div_iff₀ (by positivity),add_mul,div_mul_eq_mul_div,
    ← le_sub_iff_add_le,div_le_iff₀ (by positivity)]
  have hh : 0.55*(74+w)*(74+u) ≤ 5476 := by
    have h1 : 74+w ≤ 99 := by linarith only [hw]
    have h2 : 74+u ≤ 99 := by linarith only [hw,h]
    linarith only [mul_le_mul h1 h2 (by positivity) (by norm_num)]
  linarith only [mul_le_mul_of_nonneg_right hh (sub_nonneg.mpr h)]

end Pade

section Long
/-! Long gaps down to score 15/4, using the actual contact slope. -/
variable {β m x r : ℝ}

theorem short9_amp_positive (hm : 3.75 ≤ m) (hu : m ≤ 5) (hx : 0 ≤ m-x) (hy : m-x ≤ 5/4)
    (hr : 1 ≤ r) (he : r*gaussianOmega (m-x) = m) :
    m^2/2 + m*hazardScale (m-x) - (log r - log (1+r)/2) ≤ short9AmpPade (m*x) := by
  have hp : 0 < m := by linarith only [hm]
  have ht : 0 < m-5/4 := by linarith only [hm]
  have hw : m*x ≤ 25 := by
    linarith only [pow_le_pow_left₀ hp.le hu 2,mul_le_mul_of_nonneg_left hx hp.le]
  have hv := short9_amp_move (u := m*(m-5/4)) (by positivity)
    (mul_le_mul_of_nonneg_left (by linarith only [hy]) hp.le) hw
  linarith only [hv,hy,short9_amp_endpoint hm hu,short9_amp_credit hm hr hx hy he,
    mul_le_mul_of_nonneg_left (positive_scale hx hy) hp.le,
    mul_le_mul_of_nonneg_right hm (sub_nonneg.mpr hy)]

theorem short9_amp_long (hp : Law p) (hv : ∀ i, 0 < p i → v i ≤ 0)
    (ht : ∃ i, 0 < p i ∧ v i = 0)
    (hb : 0 < β) (hb' : β ≤ 1/37)
    (hm : 3.75 ≤ gaussianM p v x) (hu : gaussianM p v x ≤ 5)
    (hy : gaussianM p v x - x ≤ 5/4) :
    logGap (gaussianJ p v) x < log (1+β*x*gaussianM p v x)/β := by
  let m := gaussianM p v x
  let r := m/gaussianOmega (m-x)
  have he : r * gaussianOmega (m-x) = m := div_mul_cancel₀ _ (gaussianOmega_pos _).ne'
  obtain ⟨hr,hk⟩ := tilt_power_bound hp hv ht (x := x) (by linarith only [hm,hy]) rfl he
  have hx : 0 < x := by linarith only [hm,hy]
  have hm' := gaussianM_pos hp v x
  have h := short9_amp_pade hb hb' (mul_pos hm' hx)
  rw [show β*(gaussianM p v x*x) = β*x*gaussianM p v x by ring] at h
  refine lt_of_le_of_lt (hk.trans ?_) h
  rcases le_total m x with hmx|hmx
  · obtain ⟨i,hi,hv'⟩ := ht
    have hh : x/2 ≤ m := by simpa [m,gaussianM,hv'] using gaussianJ_slope hp hi v (-x)
    exact short9_amp_negative hm hu hmx hh hr
  exact short9_amp_positive hm hu (sub_nonneg.mpr hmx) hy hr he

end Long

end Selection
