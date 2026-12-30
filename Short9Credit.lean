import Gap9Floor

/-! A direct Mills loss bound at 7/4 and its extension by a global tangent. -/
noncomputable section
open Real MeasureTheory Set Filter ProbabilityTheory
open scoped Topology
namespace Selection

section Credit
theorem short9_end :
    gaussianOmega 1.75 ≤ 0.1 ∧ hazardScale 1.75 ≤ 0.47 := by
  have hu : 0.89 ≤ gaussianPhi 1.75 := by
    apply le_trans _ (gaussianPhi_mono (show (5/4:ℝ) ≤ 1.75 by norm_num))
    apply le_trans _ (strong_CDF_floor (by norm_num))
    unfold strongPrimitive
    linarith only [strong_omega_zero.1]
  have hp := gaussianPhi_pos 1.75
  have ht := gaussianPhi_mul_omega 1.75
  rw [strong_pdf_id] at ht
  constructor
  · have he : exp (-((1.75:ℝ)^2)/2) ≤ 0.22 := by
      rw [neg_div,exp_neg,← one_div,div_le_iff₀ (exp_pos _)]
      apply le_trans _ (mul_le_mul_of_nonneg_left (SharpGap.pade_exp _) (by norm_num))
      norm_num [SharpGap.num,SharpGap.den]
    apply le_of_mul_le_mul_left _ hp
    linarith only [ht,hu,mul_le_mul strong_omega_zero.2.le he (exp_pos _).le (by norm_num)]
  have hl : 2.13 ≤ gaussianOmega (-1.75) := by
    by_contra! h
    have hu' : millsL (-1.75) ≤ 0.38 := by unfold millsL; linarith only [h]
    have hh := millsQ_pos (-1.75)
    unfold millsQ millsV at hh
    linarith only [hh, mul_le_mul hu' h.le (gaussianOmega_pos _).le (by norm_num),
      pow_le_pow_left₀ (millsL_pos _).le hu' 2]
  have he := gaussianPhi_mul_omega (-1.75)
  rw [strong_pdf_id,neg_sq,← ht] at he
  have hs := log_le_sub_one_of_pos (one_div_pos.mpr hp)
  rw [log_div one_ne_zero hp.ne',log_one] at hs
  have ha := mul_le_mul_of_nonneg_right hs hp.le
  rw [sub_mul,sub_mul,one_mul,one_div,inv_mul_cancel₀ hp.ne'] at ha
  rw [hazardScale,div_le_iff₀ (gaussianOmega_pos _),normalLoss]
  apply le_of_mul_le_mul_right _ hp
  linarith only [he,ha,triad_phi_add_neg 1.75,mul_le_mul_of_nonneg_left hl (gaussianPhi_pos (-1.75)).le,
    gaussianPhi_pos (-1.75)]

theorem short9_scale {y : ℝ} (hy : 0 ≤ y) (hy' : y ≤ 1.75) :
    hazardScale y ≤ 0.47 + 0.31 * (1.75-y) := by
  have hd (t : ℝ) (ht : 0 ≤ t) : -0.31 ≤ deriv hazardScale t := by
    have hs := millsScale_strict.monotone ht
    rw [show millsL 0 = gaussianOmega 0 by simp [millsL],mul_comm (gaussianOmega 0),
      mul_div_cancel_right₀ _ (gaussianOmega_pos _).ne',normalLoss,long_phi_zero,
      one_div,log_inv,neg_neg] at hs
    have hu := (le_div_iff₀ (gaussianOmega_pos t)).mp hs
    change log 2 * gaussianOmega t ≤ millsL t * normalLoss t at hu
    rw [(hazardScale_deriv t).deriv,(gaussianOmega_deriv t).deriv,
      le_div_iff₀ (pow_pos (gaussianOmega_pos _) _)]
    unfold millsL at hu
    linarith only [mul_le_mul_of_nonneg_right hu (gaussianOmega_pos t).le,
      mul_le_mul_of_nonneg_right (show (0.69:ℝ) ≤ log 2 by linarith [log_two_gt_d9])
        (sq_nonneg (gaussianOmega t))]
  rcases hy'.eq_or_lt with e|e
  · rw [e]
    linarith [short9_end.2]
  obtain ⟨z,hz,he⟩ := exists_hasDerivAt_eq_slope hazardScale (deriv hazardScale) e
    (fun t _ => (hazardScale_deriv t).continuousAt.continuousWithinAt)
    (fun t _ => (hazardScale_deriv t).differentiableAt.hasDerivAt)
  linarith [(le_div_iff₀ (sub_pos.mpr e)).mp ((hd z (hy.trans hz.1.le)).trans_eq he),
    short9_end.2]

theorem short9_log_omega {y : ℝ} (hu : y ≤ 1.75) :
    log (gaussianOmega y) ≤ log (gaussianOmega (1.75)) + 1.85*(1.75-y) := by
  rcases hu.eq_or_lt with h|h
  · rw [h]
    linarith
  obtain ⟨z,hz,he⟩ := exists_hasDerivAt_eq_slope (fun t => log (gaussianOmega t))
    (fun t => -millsL t) h
    (fun t _ => (gaussianOmega_log_deriv t).continuousAt.continuousWithinAt)
    (fun t _ => gaussianOmega_log_deriv t)
  have ht : millsL z ≤ 1.85 := by
    refine (millsL_strict hz.2).le.trans ?_
    unfold millsL
    linarith [short9_end.1]
  have hh := (le_div_iff₀ (sub_pos.mpr h)).mp
    ((neg_le_neg ht).trans_eq he)
  linarith

theorem short9_credit {y m r : ℝ} (hm : 4 ≤ m) (hr : 1 ≤ r)
    (hy : 0 ≤ y) (hu : y ≤ 1.75) (he : r*gaussianOmega y=m) :
    1.74 - 0.925*(1.75-y) ≤ log r - log (1+r)/2 := by
  have hp : 0 < r := by linarith
  have h1 : 40*gaussianOmega 1.75 ≤ r*gaussianOmega y := by linarith [short9_end.1]
  have h2 := log_le_log (mul_pos (by norm_num) (gaussianOmega_pos _)) h1
  rw [log_mul (by norm_num) (gaussianOmega_pos _).ne',
    log_mul hp.ne' (gaussianOmega_pos _).ne'] at h2
  have h3 : 3.68 < log 40 := log_floor_cert (by norm_num) 3 16 (by decide) (by norm_num)
  have h4 : gaussianOmega y ≤ 0.8 := by
    linarith [gaussianOmega_strictAnti.antitone hy,strong_omega_zero.2]
  have h5 : (1+r)/r ≤ 1.2 := by
    rw [div_le_iff₀ hp]
    linarith [mul_le_mul_of_nonneg_left h4 hp.le]
  have h6 := log_le_sub_one_of_pos (show 0 < (1+r)/r by positivity)
  rw [log_div (by positivity) hp.ne'] at h6
  linarith only [h2,h3,h5,h6,short9_log_omega hu]

end Credit

section Pade
/-! Rational form of the long-gap test below score five. -/
variable {β m x r : ℝ}

def short9Pade (w : ℝ) := 90*w/(90+w)

theorem short9_pade (hb : 0 < β) (hu : β ≤ 1/45) (hw : 0 < x) :
    short9Pade x < log (1+β*x)/β := by
  rw [lt_div_iff₀ hb]
  apply lt_of_le_of_lt _ (localCut_log (mul_pos hb hw))
  rw [short9Pade,div_mul_eq_mul_div,div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right hu (show 0 ≤ β*x^2 by positivity)]

theorem short9_negative (hm : 4 ≤ m) (hu : m ≤ 5) (hx : m ≤ x) (he : x/2 ≤ m)
    (hr : 1 ≤ r) :
    m^2/2 + m*hazardScale (m-x) - (log r - log (1+r)/2) ≤ short9Pade (m*x) := by
  have hp : 0 < m := by linarith
  have ht : 0 < x := hp.trans_le hx
  have hf : 0 < r := by linarith
  have hh := log_le_log (by positivity : 0 < 1+r) (show 1+r ≤ 2*r by linarith)
  rw [log_mul (by norm_num) hf.ne'] at hh
  have hb : -(log r - log (1+r)/2) ≤ 0.35 := by linarith [log_two_lt_d9,log_nonneg hr]
  have hz := hazardScale_bound (m-x)
  rw [neg_sub,max_eq_left (sub_nonneg.mpr hx)] at hz
  apply le_trans (b := 0.75*m^2+0.5*(m*(x-m)))
  · linarith only [hb,mul_le_mul_of_nonneg_left hz hp.le,
      mul_le_mul_of_nonneg_left hm hp.le,hm]
  have h1 : 0 ≤ m*(x-m) := mul_nonneg hp.le (sub_nonneg.mpr hx)
  have h2 : m*(x-m) ≤ m^2 := by
    linarith only [mul_le_mul_of_nonneg_left he hp.le]
  have h3 : m^2 ≤ 25 := by linarith only [pow_le_pow_left₀ hp.le hu 2]
  rw [short9Pade,le_div_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left h2 h1,mul_le_mul_of_nonneg_left h3 h1,
    mul_le_mul_of_nonneg_left h3 (sq_nonneg m),h1,sq_nonneg m]

theorem short9_endpoint (hm : 4 ≤ m) (hu : m ≤ 5) :
    m^2/2+0.47*m-1.74 ≤ short9Pade (m*(m-1.75)) := by
  have h0 := sub_nonneg.mpr hm
  have h1 : m-4 ≤ 1 := by linarith only [hu]
  have ht : 0 < m-1.75 := by linarith only [hm]
  have hp : 0 < m := by linarith only [hm]
  rw [short9Pade,le_div_iff₀ (by positivity)]
  linarith only [pow_le_pow_left₀ h0 h1 2,pow_le_pow_left₀ h0 h1 3,
    pow_le_pow_left₀ h0 h1 4,sq_nonneg (m-4),h0,
    mul_le_mul_of_nonneg_left h1 h0,mul_le_mul_of_nonneg_left h1 (sq_nonneg (m-4)),
    mul_le_mul_of_nonneg_left h1 (pow_nonneg h0 3)]

theorem short9_move {u w : ℝ} (hu : 0 ≤ u) (h : u ≤ w) (hw : w ≤ 25) :
    short9Pade u+0.6*(w-u) ≤ short9Pade w := by
  have ha := hu.trans h
  rw [short9Pade,short9Pade,le_div_iff₀ (by positivity),add_mul,div_mul_eq_mul_div,
    ← le_sub_iff_add_le,div_le_iff₀ (by positivity)]
  have hh : 0.6*(90+w)*(90+u) ≤ 8100 := by
    have h1 : 90+w ≤ 115 := by linarith only [hw]
    have h2 : 90+u ≤ 115 := by linarith only [hw,h]
    linarith only [mul_le_mul h1 h2 (by positivity) (by norm_num)]
  linarith only [mul_le_mul_of_nonneg_right hh (sub_nonneg.mpr h)]

end Pade

section Long
/-! Long gaps down to score four, using the actual contact slope. -/
variable {β m x r : ℝ}

theorem short9_positive (hm : 4 ≤ m) (hu : m ≤ 5) (hx : 0 ≤ m-x) (hy : m-x ≤ 1.75)
    (hr : 1 ≤ r) (he : r*gaussianOmega (m-x) = m) :
    m^2/2 + m*hazardScale (m-x) - (log r - log (1+r)/2) ≤ short9Pade (m*x) := by
  have hp : 0 < m := by linarith only [hm]
  have ht : 0 < m-1.75 := by linarith only [hm]
  have hw : m*x ≤ 25 := by
    linarith only [pow_le_pow_left₀ hp.le hu 2,mul_le_mul_of_nonneg_left hx hp.le]
  have hv := short9_move (u := m*(m-1.75)) (by positivity)
    (mul_le_mul_of_nonneg_left (by linarith only [hy]) hp.le) hw
  linarith only [hv,hy,short9_endpoint hm hu,short9_credit hm hr hx hy he,
    mul_le_mul_of_nonneg_left (short9_scale hx hy) hp.le,
    mul_le_mul_of_nonneg_right hm (sub_nonneg.mpr hy)]

variable {n : ℕ} {p v : Fin n → ℝ}

theorem short9_long (hp : Law p) (hv : ∀ i, 0 < p i → v i ≤ 0)
    (ht : ∃ i, 0 < p i ∧ v i = 0)
    (hb : 0 < β) (hb' : β ≤ 1/45)
    (hm : 4 ≤ gaussianM p v x) (hu : gaussianM p v x ≤ 5)
    (hy : gaussianM p v x - x ≤ 1.75) :
    logGap (gaussianJ p v) x < log (1+β*x*gaussianM p v x)/β := by
  let m := gaussianM p v x
  let r := m/gaussianOmega (m-x)
  have he : r * gaussianOmega (m-x) = m := div_mul_cancel₀ _ (gaussianOmega_pos _).ne'
  obtain ⟨hr,hk⟩ := tilt_power_bound hp hv ht (x := x) (by linarith only [hm,hy]) rfl he
  have hx : 0 < x := by linarith only [hm,hy]
  have hm' := gaussianM_pos hp v x
  have h := short9_pade hb hb' (mul_pos hm' hx)
  rw [show β*(gaussianM p v x*x) = β*x*gaussianM p v x by ring] at h
  refine lt_of_le_of_lt (hk.trans ?_) h
  rcases le_total m x with hmx|hmx
  · obtain ⟨i,hi,hv'⟩ := ht
    have hh : x/2 ≤ m := by simpa [m,gaussianM,hv'] using gaussianJ_slope hp hi v (-x)
    exact short9_negative hm hu hmx hh hr
  exact short9_positive hm hu (sub_nonneg.mpr hmx) hy hr he

end Long

section Stein
/-! Recover the displacement of the reference mode in the covariance test. -/
theorem short9_covariance (s l : ℝ) :
    Integrable (fun t => nearF s t * nearProduct s l t) ∧
    (∫ t, nearF s t * nearProduct s l t)  = deriv (gaussianM (nearUniform 1) 0) s - (gaussianM (nearUniform 1) 0 s-l)^2 := by
  have hp := nearUniform_law (show 0 < 1 by decide)
  obtain ⟨h0,e0⟩ := near_mass hp 0 s
  obtain ⟨h1,e1⟩ := near_first hp 0 s
  obtain ⟨h2,e2,h3,e3⟩ := nearMix_moments s
  unfold nearF at h2 e2 h3 e3 ⊢
  let f := nearDensity (nearUniform 1) 0 s
  have he : (fun t => f t * nearProduct s l t) =
      fun t => (f t * millsL t)*l + (f t * gaussianOmega (t-s))*l -
        f t*l^2 - f t * gaussianOmega (t-s) * millsL t := by
    ext t
    unfold nearProduct
    ring
  unfold f at he
  rw [he]
  have h4 := (h1.mul_const l).add'' (h2.mul_const l)
  have h5 := h4.sub' (h0.mul_const (l^2))
  refine ⟨h5.sub' h3,?_⟩
  rw [integral_sub h5 h3,integral_sub h4 (h0.mul_const (l^2)),
    integral_add (h1.mul_const l) (h2.mul_const l),
    integral_mul_right,integral_mul_right,integral_mul_right,
    e0,e1,e2,e3,nearSecond_eq hp]
  ring


theorem short9_stein {s z C : ℝ} (h : ∀ t,
    1 ≤ C*nearProduct s (millsL z) t + nearSteinD (t-z) +
      (gaussianOmega (t-s) - millsL t)*nearStein (t-z)) :
    1 ≤ C*(deriv (gaussianM (nearUniform 1) 0) s -
      (gaussianM (nearUniform 1) 0 s-millsL z)^2) := by
  have hp := nearUniform_law (show 0 < 1 by decide)
  let A := fun t => nearStein (t-z)
  let D := fun t => nearSteinD (t-z)
  let G := fun t => nearF s t * (gaussianOmega (t-s) - millsL t)
  let P := fun t => nearF s t * nearProduct s (millsL z) t
  have hA (t : ℝ) : HasDerivAt A (D t) t := by
    simpa only [A,D,Function.comp_def,mul_one] using
      (nearStein_deriv (t-z)).comp t ((hasDerivAt_id' t).sub_const z)
  have hF (t : ℝ) : HasDerivAt (nearF s) (G t) t := nearF_deriv s t
  have hAc := continuous_iff_continuousAt.mpr fun t => (hA t).continuousAt
  have hDc : Continuous D := by
    have hr : Continuous (fun t => (t-z)^2/9) :=
      ((continuous_id.sub continuous_const).pow 2).div_const _
    exact (continuous_const.sub hr).div ((continuous_const.add hr).pow 2)
      (fun t => (sq_pos_of_pos (nearH_pos (t-z))).ne')
  have hAb : ∃ C, ∀ t, ‖A t‖ ≤ C :=
    ⟨2,fun t => by rw [Real.norm_eq_abs]; exact (nearStein_bound _).1⟩
  have hDb : ∃ C, ∀ t, ‖D t‖ ≤ C :=
    ⟨1,fun t => by rw [Real.norm_eq_abs]; exact (nearStein_bound _).2⟩
  have hi : Integrable (nearF s) := (near_mass hp 0 s).1
  have hz' : (∫ t, nearF s t) = 1 := (near_mass hp 0 s).2
  have hg : Integrable G := by
    simpa only [G,nearF,mul_sub] using (nearMix_moments s).1.sub' (near_first hp 0 s).1
  have h1 := hg.bdd_mul hAc.aestronglyMeasurable hAb
  have h2 := hi.bdd_mul hDc.aestronglyMeasurable hDb
  have h3 := hi.bdd_mul hAc.aestronglyMeasurable hAb
  have hparts := integral_mul_deriv_eq_deriv_mul_of_integrable hA hF h1 h2 h3
  obtain ⟨h4,hcov⟩ := short9_covariance s (millsL z)
  change Integrable P at h4
  change (∫ t, P t) = _ at hcov
  have h5 := (h4.const_mul C).add'' h2
  have hsum := integral_mono hi (h5.add'' h1) (by
    intro t
    change nearF s t ≤ C * P t + D t * nearF s t + A t * G t
    unfold P D A G
    linarith only [mul_le_mul_of_nonneg_left (h t) (nearF_pos s t).le])
  rw [hz',integral_add h5 h1, integral_add (h4.const_mul C) h2,
    integral_mul_left,hparts] at hsum
  rw [hcov] at hsum
  linarith only [hsum]

end Stein

section Force
/-! At a curvature failure, normalize by the squared mode value. 
Completing the square lets the chord bounds improve themselves without
first rounding the displacement to a fixed absolute error. -/
variable {n : ℕ} {p v : Fin n → ℝ} {α h : ℝ}

set_option maxHeartbeats 1200000 in
theorem PriceSolution.short9_force (hs : PriceSolution α h p v)
    (hr : α-1 ≤ 1/45) {t : ℝ} (ht : 0 ≤ t)
    (he : deriv (gaussianM p v) t ≤ (α-1)*(gaussianM p v t)^2) :
    4 < gaussianM p v t := by
  obtain ⟨_,_,_,hv⟩ := hs.price
  obtain ⟨s,hy,_,hm,hd⟩ := near_match_one hs.law (fun i hi => (hv i hi).1) hs.top t
  obtain ⟨z,hz,hz'⟩ := near_mode (ht.trans hy)
  have hu := hd.trans (he.trans (mul_le_mul_of_nonneg_right hr (sq_nonneg (gaussianM p v t))))
  have hf : deriv (gaussianM (nearUniform 1) 0) s -
      (gaussianM (nearUniform 1) 0 s - millsL z)^2 ≤ (millsL z)^2/44 := by
    rw [hm]
    linarith only [hu,sq_nonneg (44*gaussianM p v t-45*millsL z)]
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
  have hl3 : 3.1 ≤ millsL z := by
    by_contra! h
    linarith only [h2,hf,pow_le_pow_left₀ hp.le h.le 2]
  have h3 := short9_stein (fun r => gap9_stein_point (c := 0.9) (d := 0.82)
    (C := 2.8) (K := 3.1) (by norm_num) (by norm_num) (by norm_num)
    (fun {_ _} h he => gap9_high_chord h he) s z r hl3 hz')
  rw [hm] at h3
  have hm' := gaussianM_pos hs.law v t
  by_contra! h
  linarith only [h3,hu,sq_nonneg (gaussianM p v t-millsL z),pow_le_pow_left₀ hm'.le h 2]

end Force

end Selection
