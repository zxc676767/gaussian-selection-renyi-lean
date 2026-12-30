import Power10Flux

/-! A small-score reduction for nonnegative initial drift.
If the remaining finite-cutoff branch is nonempty its cutoff is in [0,1),
its score is below two, and its offset is below 7/4. -/
noncomputable section
open Real MeasureTheory Set Filter ProbabilityTheory
open scoped Topology
namespace Selection

set_option maxHeartbeats 1800000

theorem power10_l_zero : 0.797 ≤ millsL 0 := by
  unfold millsL
  linarith only [strong_omega_zero.1]

def power10H68 (z : ℝ) := power10E (0.68*z)
def power10J68 (z : ℝ) := 0.537*z*(1+0.34*z)

theorem power10_small_drop {W V U s z : ℝ} (hw : 0.797 ≤ W) (hv : 0 ≤ V) (hs : 0 ≤ s)
    (hz : 0 ≤ z) (hh : V * power10E (s*z) ≤ U) (hb : U ≤ W)
    (hu : 1-s^2 ≤ U*s) :
    power10J68 z ≤ (W-V)*power10H68 z := by
  rcases le_total 0.68 s with h|h
  · have h1 : power10H68 z ≤ power10E (s*z) := by
      have h2 := mul_le_mul_of_nonneg_right h hz
      unfold power10H68 power10E
      linarith only [h2,pow_le_pow_left₀ (show 0 ≤ 0.68*z by positivity) h2 2]
    have h2 := (mul_le_mul_of_nonneg_left h1 hv).trans (hh.trans hb)
    have h3 := mul_le_mul_of_nonneg_right hw
      (show 0 ≤ 0.68*z+(0.68*z)^2/2 by positivity)
    unfold power10H68 power10E at h2 ⊢
    unfold power10J68
    linarith only [h2,h3,hz,sq_nonneg z]
  have h0 : 0 < power10E (s*z) := by unfold power10E; positivity
  have hp : 0 < power10H68 z := by unfold power10H68 power10E; positivity
  have h1 : 0.537 ≤ U*s := by linarith only [hu,pow_le_pow_left₀ hs h 2]
  have h2 : 0.537*z*(1+s*z/2) ≤ (W-V)*power10E (s*z) := by
    have hm := mul_le_mul_of_nonneg_right h1 (show 0 ≤ z*(1+s*z/2) by positivity)
    have hn := mul_le_mul_of_nonneg_right hb h0.le
    unfold power10E at hh hn ⊢
    linarith only [hm,hn,hh]
  have he : (1+0.34*z)*power10E (s*z) ≤ (1+s*z/2)*power10H68 z := by
    unfold power10H68 power10E
    linear_combination (z/2 + (s+0.68)*z^2/2 + s*0.68*z^3/4) * h
  apply le_of_mul_le_mul_right _ h0
  unfold power10J68
  linarith only [mul_le_mul_of_nonneg_right h2 hp.le,
    mul_le_mul_of_nonneg_left he (show 0 ≤ 0.537*z by positivity)]

theorem power10_small_gain {a t k x : ℝ} (ha : 0 ≤ a) (hk : 1 ≤ k)
    (hb : 0 ≤ millsL a-k*gaussianOmega (a-x)) (ht : a ≤ t) :
    power10J68 (power10X a t) ≤
      (millsL a-k*gaussianOmega (t-x))*power10H68 (power10X a t) := by
  have h0 : 0 ≤ power10X a t := sub_nonneg.mpr (millsL_strict.monotone ht)
  have h1 : power10X a t ≤ (t-x)-(a-x) := by
    unfold power10X millsL
    linarith only [gaussianOmega_strictAnti.antitone ht]
  have he := mul_le_mul_of_nonneg_left (power10_chord h0 h1) (zero_le_one.trans hk)
  rw [← mul_assoc] at he
  apply power10_small_drop (power10_l_zero.trans (millsL_strict.monotone ha))
    (mul_nonneg (zero_le_one.trans hk) (gaussianOmega_pos _).le) (millsL_pos _).le
    h0 he (sub_nonneg.mp hb)
  have h := millsQ_pos (a-x)
  unfold millsQ millsV at h
  linarith only [h,mul_le_mul_of_nonneg_right hk
    (mul_pos (gaussianOmega_pos (a-x)) (millsL_pos (a-x))).le]



theorem power10_small_poly {z R v : ℝ} (hz : 0 ≤ z) (hv : v ≤ 1)
    (hR : power10J68 z ≤ (R-z)*power10H68 z) :
    z-0.71 ≤ z*(0.64-0.31*z+0.072*z^2)*R-(0.64-0.62*z+0.216*z^2)*v := by
  have hp : 0 ≤ 0.64-0.31*z+0.072*z^2 := by linarith only [sq_nonneg (0.144*z-0.31)]
  have hn : 0 ≤ 0.64-0.62*z+0.216*z^2 := by linarith only [sq_nonneg (0.432*z-0.62)]
  have hg : (z-0.71+(0.64-0.62*z+0.216*z^2))*power10H68 z ≤
      z*(0.64-0.31*z+0.072*z^2)*(z*power10H68 z+power10J68 z) := by
    have h : 0 ≤ 0.000020175631+0.000019029614*z+0.000021443833*z^2+0.0000179582*z^3+
        0.000022472645*z^4+0.000018910266*z^5+0.000020102751*z^6 := by positivity
    unfold power10J68 power10H68 power10E
    linear_combination h + sq_nonneg (0.264537-1.088047*z+0.786155*z^2-0.128943*z^3) +
      mul_nonneg hz (sq_nonneg (0.493192-1.089168*z+0.439492*z^2))
  have hh : z-0.71+(0.64-0.62*z+0.216*z^2) ≤ z*(0.64-0.31*z+0.072*z^2)*R := by
    apply le_of_mul_le_mul_right _ (show 0 < power10H68 z by unfold power10H68 power10E; positivity)
    linarith only [hg,mul_le_mul_of_nonneg_left hR (mul_nonneg hz hp)]
  linarith only [hh,mul_le_mul_of_nonneg_left hv hn]

theorem Power10Law.small_mean {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {a x C k m : ℝ} (h : Power10Law μ a (power10W x C k))
    (hc : 0 ≤ C) (hk : 1 ≤ k) (hs : 0 ≤ millsL a-k*gaussianOmega (a-x))
    (he : (∫ t, millsL t ∂μ) = m) (ha : 0 ≤ a) : m ≤ millsL a+0.71 := by
  have hx (t : ℝ) : HasDerivAt (power10X a) (millsV t) t := (millsL_deriv t).sub_const _
  have hp (t : ℝ) (ht : a ≤ t) : 0 ≤ power10X a t := sub_nonneg.mpr (millsL_strict.monotone ht)
  have hd (z : ℝ) : HasDerivAt (fun u => u*(0.64-0.31*u+0.072*u^2))
      (0.64-0.62*z+0.216*z^2) z := by
    have hi := hasDerivAt_id' z
    convert hi.mul (((hi.const_mul 0.31).const_sub 0.64).add ((hi.pow 2).const_mul 0.072)) using 1
    norm_num
    ring
  apply h.offset_test hc he (fun t => (hd _).comp t (hx t)) (by simp [power10X])
  · intro t ht
    apply mul_nonneg (hp t ht)
    linarith only [sq_nonneg (0.144*power10X a t-0.31)]
  intro t ht
  apply power10_small_poly (hp t ht) (millsV_lt_one t).le
  rw [show (millsL t-k*gaussianOmega (t-x))-power10X a t = millsL a-k*gaussianOmega (t-x)
    by unfold power10X;ring]
  exact power10_small_gain ha hk hs ht

theorem power10_small_offset {x k a : ℝ} (hx : 0 ≤ x) (hk : 1 ≤ k)
    (hc : 0 ≤ millsL a-k*gaussianOmega (a-x)) (ha : a < 1) :
    0 ≤ a ∧ x < 7/4 := by
  have hu := mul_le_mul_of_nonneg_right hk (gaussianOmega_pos (a-x)).le
  constructor
  · have hw := gaussianOmega_strictAnti.antitone (sub_le_self a hx)
    unfold millsL at hc
    linarith only [hc,hw,hu]
  by_contra! hn
  have he : 1.29 ≤ gaussianOmega (-0.75) := by
    by_contra! hl
    have hL : millsL (-0.75) < 0.54 := by unfold millsL;linarith only [hl]
    have hh := millsQ_pos (-0.75)
    unfold millsQ millsV at hh
    linarith only [hh,pow_le_pow_left₀ (millsL_pos _).le hL.le 2,
      mul_le_mul hL.le hl.le (gaussianOmega_pos _).le (by norm_num)]
  have h1 := millsL_strict ha
  have hv := gaussianOmega_strictAnti.antitone (show a-x ≤ -0.75 by linarith only [ha,hn])
  unfold millsL at hc h1
  linarith only [hc,h1,hv,hu,he,moment_short_one]

theorem power10_remaining {x : ℝ} (hx : 0 ≤ x) {p : ℝ → ℝ}
    (hp : Monotone p) (hb : BddAbove (range p)) (hn : ∀ t, 0 ≤ p t)
    [IsProbabilityMeasure (osc9Measure x p)]
    {m q r : ℝ} (he : ∫ t, millsL t ∂osc9Measure x p = m)
    (hg : ∫ t, millsQ t ∂osc9Measure x p = q)
    (hr : ∫ t, wr9R t ∂osc9Measure x p = r)
    (hm : m ≤ 5) {C k a : ℝ} (hC : 0 < C) (hk : 1 ≤ k)
    (hd : ∀ᵐ t : ℝ, osc9Density x p t =
      (Ioi a).indicator (fun v => C*gaussianOmega v*gaussianPhi (v-x)^k) t)
    (hc : 0 ≤ millsL a-k*gaussianOmega (a-x)) (hD : 0 ≤ osc9D m q r) :
    0 ≤ a ∧ a < 1 ∧ x < 7/4 ∧ m < 2 := by
  have ha : a < 1 := by
    by_contra! hh
    exact not_lt_of_ge hD (power10_flux hx hp hb hn he hg hr hm hC hk hd (Or.inr hh) hc)
  obtain ⟨ha0,hx'⟩ := power10_small_offset hx hk hc ha
  refine ⟨ha0,ha,hx',?_⟩
  have h : Power10Law (osc9Measure x p) a (power10W x C k) :=
    power10_law hx hp hb hn hd
  have hu := h.small_mean hC.le hk hc he ha0
  have h1 := millsL_strict ha
  unfold millsL at hu h1
  linarith only [hu,h1,moment_short_one]

theorem power10_large {x : ℝ} (hx : 0 ≤ x) {p : ℝ → ℝ}
    (hp : Monotone p) (hb : BddAbove (range p)) (hn : ∀ t, 0 ≤ p t)
    [IsProbabilityMeasure (osc9Measure x p)]
    {m q r : ℝ} (he : ∫ t, millsL t ∂osc9Measure x p = m)
    (hg : ∫ t, millsQ t ∂osc9Measure x p = q)
    (hr : ∫ t, wr9R t ∂osc9Measure x p = r)
    (hm : m ≤ 5) {C k a : ℝ} (hC : 0 < C) (hk : 1 ≤ k)
    (hd : ∀ᵐ t : ℝ, osc9Density x p t =
      (Ioi a).indicator (fun v => C*gaussianOmega v*gaussianPhi (v-x)^k) t)
    (hl : 2 ≤ m ∨ 7/4 ≤ x ∨ 1 ≤ a) (hc : 0 ≤ millsL a-k*gaussianOmega (a-x)) :
    osc9D m q r < 0 := by
  by_contra! hD
  obtain ⟨_,ha,hx',hm'⟩ := power10_remaining hx hp hb hn he hg hr hm hC hk hd hc hD
  rcases hl with h|h|h
  · exact not_lt_of_ge h hm'
  · exact not_lt_of_ge h hx'
  exact not_lt_of_ge h ha

end Selection
