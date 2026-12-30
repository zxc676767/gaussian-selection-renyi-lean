import Power10Hom
import Power10Cap

noncomputable section
open Real MeasureTheory Set Filter ProbabilityTheory
open scoped Topology
namespace Selection

set_option maxHeartbeats 2500000
def power10H55 (z : ℝ) := power10E (0.55*z)
def power10J55 (z : ℝ) := 0.6975*z*(1+0.275*z)

theorem power10_compact_drop {W V U s z : ℝ} (hw : 1.28 ≤ W) (hv : 0 ≤ V) (hs : 0 ≤ s)
    (hz : 0 ≤ z) (hh : V * power10E (s*z) ≤ U) (hb : U ≤ W)
    (hu : 1-s^2 ≤ U*s) :
    power10J55 z ≤ (W-V)*power10H55 z := by
  rcases le_total 0.55 s with h|h
  · have h1 : power10H55 z ≤ power10E (s*z) := by
      have h2 := mul_le_mul_of_nonneg_right h hz
      unfold power10H55 power10E
      linarith only [h2,pow_le_pow_left₀ (show 0 ≤ 0.55*z by positivity) h2 2]
    have h2 := (mul_le_mul_of_nonneg_left h1 hv).trans (hh.trans hb)
    have h3 := mul_le_mul_of_nonneg_right hw
      (show 0 ≤ 0.55*z+(0.55*z)^2/2 by positivity)
    unfold power10H55 power10E at h2 ⊢
    unfold power10J55
    linarith only [h2,h3,hz,sq_nonneg z]
  have h0 : 0 < power10E (s*z) := by unfold power10E; positivity
  have hp : 0 < power10H55 z := by unfold power10H55 power10E; positivity
  have h1 : 0.6975 ≤ U*s := by linarith only [hu,pow_le_pow_left₀ hs h 2]
  have h2 : 0.6975*z*(1+s*z/2) ≤ (W-V)*power10E (s*z) := by
    have hm := mul_le_mul_of_nonneg_right h1 (show 0 ≤ z*(1+s*z/2) by positivity)
    have hn := mul_le_mul_of_nonneg_right hb h0.le
    unfold power10E at hh hn ⊢
    linarith only [hm,hn,hh]
  have he : (1+0.275*z)*power10E (s*z) ≤ (1+s*z/2)*power10H55 z := by
    unfold power10H55 power10E
    linear_combination (z/2 + (s+0.55)*z^2/2 + s*0.55*z^3/4) * h
  apply le_of_mul_le_mul_right _ h0
  unfold power10J55
  linarith only [mul_le_mul_of_nonneg_right h2 hp.le,
    mul_le_mul_of_nonneg_left he (show 0 ≤ 0.6975*z by positivity)]

theorem power10_compact_gain {a t k x : ℝ} (ha : 1 ≤ a) (hk : 1 ≤ k)
    (hb : 0 ≤ millsL a-k*gaussianOmega (a-x)) (ht : a ≤ t) :
    power10J55 (power10X a t) ≤
      (millsL a-k*gaussianOmega (t-x))*power10H55 (power10X a t) := by
  have h0 : 0 ≤ power10X a t := sub_nonneg.mpr (millsL_strict.monotone ht)
  have h1 : power10X a t ≤ (t-x)-(a-x) := by
    unfold power10X millsL
    linarith only [gaussianOmega_strictAnti.antitone ht]
  have he := mul_le_mul_of_nonneg_left (power10_chord h0 h1) (zero_le_one.trans hk)
  rw [← mul_assoc] at he
  apply power10_compact_drop (power10_l_one.trans (millsL_strict.monotone ha))
    (mul_nonneg (zero_le_one.trans hk) (gaussianOmega_pos _).le) (millsL_pos _).le
    h0 he (sub_nonneg.mp hb)
  have h := millsQ_pos (a-x)
  unfold millsQ millsV at h
  linarith only [h,mul_le_mul_of_nonneg_right hk
    (mul_pos (gaussianOmega_pos (a-x)) (millsL_pos (a-x))).le]


theorem power10_compact_drift {a t k x : ℝ} (ha : 1 ≤ a) (hk : 1 ≤ k)
    (hb : 0 ≤ millsL a-k*gaussianOmega (a-x)) (ht : a ≤ t) :
    power10R (power10X a t) ≤
      (millsL t-k*gaussianOmega (t-x))*power10D (power10X a t) := by
  have he (z : ℝ) : power10H55 z = power10D z := by
    unfold power10H55 power10E power10D
    ring
  have h := power10_compact_gain ha hk hb ht
  rw [he] at h
  unfold power10J55 at h
  unfold power10R
  rw [show millsL t-k*gaussianOmega (t-x) =
    power10X a t+(millsL a-k*gaussianOmega (t-x)) by unfold power10X;ring]
  linarith only [h]

theorem power10_flux_scalar {d y x R v : ℝ} (hx : 0 ≤ x) (hd : 0 ≤ d) (hu : d ≤ 1)
    (hy : 0 ≤ y) (hv : y ≤ 1.05) (hr : power10R x ≤ R*power10D x)
    (hl : 0 ≤ 1-v) (hh : power10P (y+x)*(1-v) ≤ 1) :
    (1.28+d+y)*(x-d)^3+2.4*(x-d)^2+
    ((1.28+d+y)*(4.635+4.12*(y+x)-3*(1.28+d+y))+2.4)*(1-v)-
      power10L d y*(x-d)-1.675 ≤ power10F d y x*R-power10N d y x*v := by
  obtain ⟨hS,hT⟩ := power10_flux_signs hx hd hu hy hv
  have he := mul_nonneg hS (sub_nonneg.mpr hh)
  have hf := mul_nonneg hT hl
  have hk := mul_le_mul_of_nonneg_left hr (power10_flux_pos hx hd hu hy hv)
  apply le_of_mul_le_mul_right _ (show 0 < power10D x by unfold power10D;positivity)
  unfold power10T at hf
  have ht : 0 ≤ power10S d y x+
      (power10N d y x-((1.28+d+y)*(4.635+4.12*(y+x)-3*(1.28+d+y))+2.4))*
        power10D x*(1-v) := by linarith only [he,hf]
  unfold power10S at ht
  linarith only [ht,hk]

theorem power10_compact_point {a t k x m d y : ℝ} (ha : 1 ≤ a) (hk : 1 ≤ k)
    (hb : 0 ≤ millsL a-k*gaussianOmega (a-x)) (ht : a ≤ t) (hm : 0 ≤ m)
    (hd : 0 ≤ d) (hu : d ≤ 1) (hy : 0 ≤ y) (hv : y ≤ 1.05)
    (he : d = m-millsL a) (he' : y = millsL a-1.28) :
    power10Small m t - power10L d y*(millsL t-m) - 1.675 ≤
      power10F d y (power10X a t)*(millsL t-k*gaussianOmega (t-x))-
        power10N d y (power10X a t)*millsV t := by
  have ht' := ha.trans ht
  have hz : y+power10X a t = millsL t-1.28 := by
    unfold power10X
    linarith only [he']
  have hp : power10X a t-d = millsL t-m := by
    unfold power10X
    linarith only [he]
  have hm' : 1.28+d+y = m := by linarith only [he,he']
  have hx : 0 ≤ power10X a t := sub_nonneg.mpr (millsL_strict.monotone ht)
  have h := power10_flux_scalar hx hd hu hy hv (power10_compact_drift ha hk hb ht)
    (sub_nonneg.mpr (millsV_lt_one t).le) (by rw [hz];exact (power10_barrier ht').le)
  rw [hz,hp,hm'] at h
  have hi : m*(gaussianOmega t*millsQ t)+(3*m*(millsL t-m)+2.4)*(1-millsV t) ≤
      (m*(4.635+4.12*(millsL t-1.28)-3*m)+2.4)*(1-millsV t) := by
    have hw := mul_le_mul_of_nonneg_left (power10_vlower ht')
      (mul_nonneg hm (gaussianOmega_pos t).le)
    unfold millsQ
    unfold millsV at hw ⊢
    linarith only [hw]
  rw [power10_small_expansion]
  linarith only [h,hi]

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {a x C k m q r : ℝ}

theorem Power10Law.offset_bound (h : Power10Law μ a (power10W x C k))
    (hc : 0 ≤ C) (hk : 1 ≤ k) (hs : 0 ≤ millsL a-k*gaussianOmega (a-x))
    (he : (∫ t, millsL t ∂μ) = m) : m ≤ millsL a+1 := by
  have hx (t : ℝ) : HasDerivAt (power10X a) (millsV t) t := (millsL_deriv t).sub_const _
  have hp (t : ℝ) (ht : a ≤ t) : 0 ≤ power10X a t := sub_nonneg.mpr (millsL_strict.monotone ht)
  apply h.offset_test hc he (fun t => (hx t).const_mul (1/2)) (by simp [power10X])
    (fun t ht => mul_nonneg (by norm_num) (hp t ht))
  intro t ht
  have h1 := mul_le_mul_of_nonneg_left
    (gaussianOmega_strictAnti.antitone (sub_le_sub_right ht x)) (zero_le_one.trans hk)
  have h2 : power10X a t ≤ millsL t-k*gaussianOmega (t-x) := by
    unfold power10X
    linarith only [h1,hs]
  change power10X a t-1 ≤ 1/2*power10X a t*(millsL t-k*gaussianOmega (t-x))-1/2*millsV t
  linarith only [mul_le_mul_of_nonneg_left h2 (hp t ht),sq_nonneg (power10X a t-1),
    millsV_lt_one t]

theorem Power10Law.compact_objective (h : Power10Law μ a (power10W x C k))
    (hc : 0 ≤ C) (hk : 1 ≤ k) (hs : 0 ≤ millsL a-k*gaussianOmega (a-x))
    (he : (∫ t, millsL t ∂μ) = m) (ha : 1 ≤ a) (hu : a ≤ 2.3) :
    (∫ t, power10Small m t ∂μ) ≤ 1.675 := by
  let d := m-millsL a
  let y := millsL a-1.28
  have hm := h.positive he
  have hl := integral_mono_ae (integrable_const (millsL a)) (h.finite pg9_L)
    (h.support.mono fun t ht => millsL_strict.monotone ht)
  simp [integral_const,he] at hl
  have hd : 0 ≤ d := sub_nonneg.mpr hl
  have hd' : d ≤ 1 := by
    unfold d
    linarith only [h.offset_bound hc hk hs he]
  have hy : 0 ≤ y := sub_nonneg.mpr (power10_l_one.trans (millsL_strict.monotone ha))
  have hy' : y ≤ 1.05 := by
    have h23 : gaussianOmega 2.3 < 0.0294 :=
      short9_inner_omega (k := 21) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hL := millsL_strict.monotone hu
    unfold y millsL
    unfold millsL at hL
    linarith only [h23,hL]
  have hR := power10_profile_deriv x C k
  have hw (t : ℝ) : 0 ≤ power10W x C k t :=
    mul_nonneg (mul_nonneg hc (gaussianOmega_pos _).le) (Real.rpow_nonneg (gaussianPhi_pos _).le _)
  have hx (t : ℝ) : HasDerivAt (power10X a) (millsV t) t := (millsL_deriv t).sub_const _
  have hG (t : ℝ) := (power10_flux_diff d y _).comp t (hx t)
  have hp : Pg9 (power10Small m) :=
    (h.affine pg9_R pg9_Q pg9_L m (-3*m^2+2.4) (3*m^3-1.8*m) (2.4-0.6*m^2-m^4)).1
  have hlin := (Pg9.cn (power10L d y)).mul (pg9_L.sub (Pg9.cn m))
  have hf := (hp.sub hlin).sub (Pg9.cn 1.675)
  have h0 : (∫ t, power10Small m t-power10L d y*(millsL t-m)-1.675 ∂μ) ≤ 0 := by
    obtain ⟨hi,hj⟩ := h.change hf
    rw [hj]
    have hcont := continuous_iff_continuousAt.mpr fun t => (hR t).continuousAt
    refine power10_one_sided (hcont.mul hf.1) hi (fun t => (hR t).mul (hG t)) ?_ ?_ ?_
    · simp [power10F,power10X]
    · exact fun t ht => mul_nonneg (hw t) (power10_flux_pos
        (show 0 ≤ power10X a t from sub_nonneg.mpr (millsL_strict.monotone ht)) hd hd' hy hy')
    intro t ht
    have hh := power10_compact_point ha hk hs ht hm.le hd hd' hy hy' rfl rfl
    change (-(power10W x C k t)*(millsL t-k*gaussianOmega (t-x)))*power10F d y (power10X a t)+
      power10W x C k t*(power10N d y (power10X a t)*millsV t)+
      power10W x C k t*(power10Small m t-power10L d y*(millsL t-m)-1.675) ≤ 0
    linarith only [mul_le_mul_of_nonneg_left hh (hw t)]
  erw [integral_sub (h.finite (hp.sub hlin)) (integrable_const _),
    integral_sub (h.finite hp) (h.finite hlin),integral_mul_left,
    integral_sub (h.finite pg9_L) (integrable_const _),integral_const,integral_const,he] at h0
  simpa using sub_nonpos.mp h0

theorem Power10Law.compact_strict (h : Power10Law μ a (power10W x C k))
    (hc : 0 ≤ C) (hk : 1 ≤ k) (hs : 0 ≤ millsL a-k*gaussianOmega (a-x))
    (he : (∫ t, millsL t ∂μ) = m) (hq : (∫ t, millsQ t ∂μ) = q)
    (hr : (∫ t, wr9R t ∂μ) = r) (ha : 1 ≤ a) (hu : a ≤ 2.3) :
    osc9D m q r < 0 := by
  have hi := h.compact_objective hc hk hs he ha hu
  unfold power10Small at hi
  rw [(h.affine pg9_R pg9_Q pg9_L m (-3*m^2+2.4) (3*m^3-1.8*m) (2.4-0.6*m^2-m^4)).2,
    hr,hq,he] at hi
  have hm := h.positive he
  have hj : m * osc9D m q r = m*r + m^2*q - 2*q^2 := by
    unfold osc9D
    field_simp
    ring
  by_contra! hn
  linarith only [hj,hi,mul_nonneg hm.le hn,sq_nonneg (m^2-q-3/5)]

/-- Nonnegative initial drift suffices for every cutoff at least one,
and for every score at least 2.3. -/
theorem power10_flux {x : ℝ} (hx : 0 ≤ x) {p : ℝ → ℝ}
    (hp : Monotone p) (hb : BddAbove (range p)) (hn : ∀ t, 0 ≤ p t)
    [IsProbabilityMeasure (osc9Measure x p)]
    {m q r : ℝ} (he : ∫ t, millsL t ∂osc9Measure x p = m)
    (hg : ∫ t, millsQ t ∂osc9Measure x p = q)
    (hr : ∫ t, wr9R t ∂osc9Measure x p = r)
    (hm : m ≤ 5) {C k a : ℝ} (hC : 0 < C) (hk : 1 ≤ k)
    (hd : ∀ᵐ t : ℝ, osc9Density x p t =
      (Ioi a).indicator (fun v => C*gaussianOmega v*gaussianPhi (v-x)^k) t)
    (hl : 2.3 ≤ m ∨ 1 ≤ a) (hc : 0 ≤ millsL a-k*gaussianOmega (a-x)) :
    osc9D m q r < 0 := by
  have h : Power10Law (osc9Measure x p) a (power10W x C k) :=
    power10_law hx hp hb hn hd
  have ha : 1 ≤ a := by
    rcases hl with hl|hl
    · by_contra! hh
      have h1 := millsL_strict hh
      have hu := h.offset_bound hC.le hk hc he
      unfold millsL at h1 hu
      linarith only [h1,hu,hl,moment_short_one]
    exact hl
  rcases le_total a 2.3 with h1|h1
  · exact h.compact_strict hC.le hk hc he hg hr ha h1
  exact h.peak_strict hC.le hk h1 hc he hg hr hm

end Selection
