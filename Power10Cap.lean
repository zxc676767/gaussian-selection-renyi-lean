import Power10Peak

/-! Nonnegative initial drift also suffices whenever the score reaches three.
The cutoff then exceeds 23/10. Two successive linear-moment estimates
establish this implication without any restriction on the offset. -/
noncomputable section
open Real MeasureTheory Set Filter ProbabilityTheory
open scoped Topology
namespace Selection

set_option maxHeartbeats 1800000

theorem power10_chord_first {W V U s z : ℝ} (hw : 2 ≤ W) (hv : 0 ≤ V) (hs : 0 ≤ s)
    (hz : 0 ≤ z) (hh : V * power10E (s*z) ≤ U) (hb : U ≤ W)
    (hu : 1-s^2 ≤ U*s) :
    0.8*z ≤ (W-V)*(1+0.4*z) := by
  have he : V*(1+s*z) ≤ U := by
    unfold power10E at hh
    linarith only [hh,mul_nonneg hv (sq_nonneg (s*z))]
  rcases le_total 0.4 s with h|h
  · linarith only [he,hb,mul_le_mul_of_nonneg_right hw hz,
      mul_le_mul_of_nonneg_right h (mul_nonneg hv hz)]
  have h1 : 0.8 ≤ U*s := by linarith only [hu,pow_le_pow_left₀ hs h 2]
  have h2 : 0.8*z ≤ (W-V)*(1+s*z) := by
    linarith only [mul_le_mul_of_nonneg_right h1 hz,he,
      mul_le_mul_of_nonneg_right hb (show 0 ≤ 1+s*z by positivity)]
  have h3 : 0 ≤ W-V := by linarith only [he,hb,mul_nonneg hv (mul_nonneg hs hz)]
  linarith only [h2,mul_le_mul_of_nonneg_left h (mul_nonneg h3 hz)]

theorem power10_cap_poly {z R v : ℝ} (hz : 0 ≤ z) (hv : v ≤ 1)
    (hR : 0.8*z ≤ (R-z)*(1+0.4*z)) :
    z - 0.665 ≤ z*(0.6-0.31*z+0.078*z^2)*R-(0.6-0.62*z+0.234*z^2)*v := by
  have hp : 0 ≤ 0.6-0.31*z+0.078*z^2 := by linarith only [sq_nonneg (0.156*z-0.31)]
  have hn : 0 ≤ 0.6-0.62*z+0.234*z^2 := by linarith only [sq_nonneg (0.468*z-0.62)]
  have hg : (z-0.665+(0.6-0.62*z+0.234*z^2))*(1+0.4*z) ≤
      z*(0.6-0.31*z+0.078*z^2)*(z*(1+0.4*z)+0.8*z) := by
    have h : 0 ≤ 0.0001024375+0.0000936171*z+0.0001006954*z^2+
        0.0001074678*z^3+0.0000945411*z^4+0.0001006775*z^5 := by positivity
    linear_combination h + sq_nonneg (0.25475-0.91162*z+0.46293*z^2) +
      mul_nonneg hz (sq_nonneg (0.33223-0.56138*z+0.17635*z^2))
  have hh : z-0.665+(0.6-0.62*z+0.234*z^2) ≤ z*(0.6-0.31*z+0.078*z^2)*R := by
    apply le_of_mul_le_mul_right _ (show 0 < 1+0.4*z by positivity)
    linarith only [hg,mul_le_mul_of_nonneg_left hR (mul_nonneg hz hp)]
  linarith only [hh,mul_le_mul_of_nonneg_left hv hn]

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {a x C k m : ℝ}

theorem Power10Law.offset_test (h : Power10Law μ a (power10W x C k)) (hc : 0 ≤ C)
    (he : (∫ t, millsL t ∂μ) = m) {G D : ℝ → ℝ} {b : ℝ}
    (hd : ∀ t, HasDerivAt G (D t) t) (hz : G a = 0)
    (hn : ∀ t, a ≤ t → 0 ≤ G t)
    (hb : ∀ t, a ≤ t → power10X a t-b ≤ G t*(millsL t-k*gaussianOmega (t-x)) - D t) :
    m ≤ millsL a+b := by
  have hR := power10_profile_deriv x C k
  have hw (t : ℝ) : 0 ≤ power10W x C k t :=
    mul_nonneg (mul_nonneg hc (gaussianOmega_pos _).le) (Real.rpow_nonneg (gaussianPhi_pos _).le _)
  have hf := (power10_xpg a).sub (Pg9.cn b)
  have h0 : (∫ t, power10X a t-b ∂μ) ≤ 0 := by
    obtain ⟨hi,hj⟩ := h.change hf
    rw [hj]
    have hu := continuous_iff_continuousAt.mpr fun t => (hR t).continuousAt
    refine power10_one_sided (hu.mul hf.1) hi (fun t => (hR t).mul (hd t)) ?_ ?_ ?_
    · simp [hz]
    · exact fun t ht => mul_nonneg (hw t) (hn t ht)
    intro t ht
    change (-(power10W x C k t)*(millsL t-k*gaussianOmega (t-x)))*G t+
        power10W x C k t*D t+power10W x C k t*(power10X a t-b) ≤ 0
    linarith only [mul_le_mul_of_nonneg_left (hb t ht) (hw t)]
  unfold power10X at h0
  erw [integral_sub ((h.finite pg9_L).sub (integrable_const _)) (integrable_const _),
    integral_sub (h.finite pg9_L) (integrable_const _),he,integral_const,integral_const] at h0
  simp at h0
  linarith only [h0]

theorem Power10Law.cap (h : Power10Law μ a (power10W x C k))
    (hc : 0 ≤ C) (hk : 1 ≤ k) (hs : 0 ≤ millsL a-k*gaussianOmega (a-x))
    (he : (∫ t, millsL t ∂μ) = m) (hm : 3 ≤ m) : 2.3 ≤ a := by
  have hx (t : ℝ) : HasDerivAt (power10X a) (millsV t) t := (millsL_deriv t).sub_const _
  have hp (t : ℝ) (ht : a ≤ t) : 0 ≤ power10X a t := sub_nonneg.mpr (millsL_strict.monotone ht)
  have hu : m ≤ millsL a+1 := by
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
  have hw : 2 ≤ millsL a := by linarith only [hu,hm]
  have hd (z : ℝ) : HasDerivAt (fun u => u*(0.6-0.31*u+0.078*u^2))
      (0.6-0.62*z+0.234*z^2) z := by
    have hi := hasDerivAt_id' z
    convert hi.mul (((hi.const_mul 0.31).const_sub 0.6).add ((hi.pow 2).const_mul 0.078)) using 1
    norm_num
    ring
  have hu' : m ≤ millsL a+0.665 := by
    apply h.offset_test hc he (fun t => (hd _).comp t (hx t)) (by simp [power10X])
    · intro t ht
      apply mul_nonneg (hp t ht)
      linarith only [sq_nonneg (0.156*power10X a t-0.31)]
    intro t ht
    have h1 : power10X a t ≤ (t-x)-(a-x) := by
      unfold power10X millsL
      linarith only [gaussianOmega_strictAnti.antitone ht]
    have hh := mul_le_mul_of_nonneg_left (power10_chord (hp t ht) h1) (zero_le_one.trans hk)
    rw [← mul_assoc] at hh
    have h2 : 1-(millsL (a-x))^2 ≤ k*gaussianOmega (a-x)*millsL (a-x) := by
      have hQ := millsQ_pos (a-x)
      unfold millsQ millsV at hQ
      linarith only [hQ,mul_le_mul_of_nonneg_right hk
        (mul_pos (gaussianOmega_pos (a-x)) (millsL_pos (a-x))).le]
    apply power10_cap_poly (hp t ht) (millsV_lt_one t).le
    rw [show (millsL t-k*gaussianOmega (t-x))-power10X a t = millsL a-k*gaussianOmega (t-x)
      by unfold power10X;ring]
    exact power10_chord_first hw (mul_nonneg (zero_le_one.trans hk) (gaussianOmega_pos _).le)
      (millsL_pos _).le (hp t ht) hh (sub_nonneg.mp hs) h2
  by_contra! hlt
  have hL := millsL_strict hlt
  have h23 : gaussianOmega 2.3 < 0.0294 :=
    short9_inner_omega (k := 21) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  unfold millsL at hL hu'
  linarith only [hm,hu',hL,h23]

theorem power10_cap {x : ℝ} (hx : 0 ≤ x) {p : ℝ → ℝ}
    (hp : Monotone p) (hb : BddAbove (range p)) (hn : ∀ t, 0 ≤ p t)
    [IsProbabilityMeasure (osc9Measure x p)]
    {m q r : ℝ} (he : ∫ t, millsL t ∂osc9Measure x p = m)
    (hg : ∫ t, millsQ t ∂osc9Measure x p = q)
    (hr : ∫ t, wr9R t ∂osc9Measure x p = r)
    (hm : m ≤ 5) {C k a : ℝ} (hC : 0 < C) (hk : 1 ≤ k)
    (hd : ∀ᵐ t : ℝ, osc9Density x p t =
      (Ioi a).indicator (fun v => C*gaussianOmega v*gaussianPhi (v-x)^k) t)
    (hl : 3 ≤ m ∨ 2.3 ≤ a) (hc : 0 ≤ millsL a-k*gaussianOmega (a-x)) :
    osc9D m q r < 0 := by
  have h : Power10Law (osc9Measure x p) a (power10W x C k) :=
    power10_law hx hp hb hn hd
  have ha : 2.3 ≤ a := hl.elim (h.cap hC.le hk hc he) id
  exact h.peak_strict hC.le hk ha hc he hg hr hm

end Selection
