import SecantCrossing

/-! The scalar secant test from Theorem 21. Calculus is local to x > 0,
with a single right-hand normalization at zero. -/
noncomputable section
open Filter Set Real
open scoped Topology
namespace Selection

/-- The differential data and the explicit envelope (envelope3).
No sign pattern for secant roots is assumed. -/
structure ScoreEnvelope (k m c : ℝ → ℝ) : Prop where
  zero : k 0 = 0
  dk : ∀ x : ℝ, 0 ≤ x → HasDerivAt k (m x) x
  dm : ∀ x : ℝ, 0 < x → HasDerivAt m (c x) x
  pos : ∀ x : ℝ, 0 < x → 0 < m x
  curve : ∀ x : ℝ, 0 < x → 0 < c x
  bound : ∀ x : ℝ, 0 < x → k x < (m x)^2 / c x * log (1 + x*c x/m x)

def gapSecant (k : ℝ → ℝ) (β x : ℝ) : ℝ := (1 - exp (-β * k x)) / x

def secantNumerator (k m : ℝ → ℝ) (β x : ℝ) : ℝ :=
  exp (-β * k x) * (1 + β*x*m x) - 1

variable {k m c : ℝ → ℝ} {β x y : ℝ}

theorem gapSecant_hasDeriv (hd : HasDerivAt k (m x) x) (β : ℝ) (hx : 0 < x) :
    HasDerivAt (gapSecant k β) (secantNumerator k m β x / x^2) x := by
  have h := (((hd.const_mul (-β)).exp.const_sub 1).div (hasDerivAt_id' x) hx.ne')
  unfold gapSecant secantNumerator
  convert h using 1
  ring

theorem secantNumerator_hasDeriv (hk : HasDerivAt k (m x) x) (hm : HasDerivAt m (c x) x)
    (β : ℝ) : HasDerivAt (secantNumerator k m β)
      (β * x * exp (-β * k x) * (c x - β*(m x)^2)) x := by
  have h := (((hk.const_mul (-β)).exp).mul
    ((((hasDerivAt_id' x).const_mul β).mul hm).const_add 1)).sub_const 1
  unfold secantNumerator
  convert h using 1
  ring


theorem ScoreEnvelope.order_gt (h : ScoreEnvelope k m c) (hb : 0 < β)
    (hx : 0 < x) (he : secantNumerator k m β x = 0) : c x / (m x)^2 < β := by
  have hm := h.pos x hx
  have hc := h.curve x hx
  have hE : exp (β * k x) = 1 + β*x*m x := by
    rw [secantNumerator, sub_eq_zero, neg_mul, exp_neg,
      inv_mul_eq_div, div_eq_one_iff_eq (exp_pos _).ne'] at he
    exact he.symm
  have heq : log (1 + β*(x*m x)) / β = k x := by
    rw [← mul_assoc, ← hE, log_exp, mul_div_cancel_left₀ _ hb.ne']
  have hbound : k x < log (1 + c x / (m x)^2 * (x*m x)) / (c x / (m x)^2) := by
    have hrat : c x / (m x)^2 * (x*m x) = x*c x/m x := by field_simp; ring
    rw [hrat, div_eq_mul_inv _ (c x / _), inv_div, mul_comm]
    exact h.bound x hx
  by_contra! hle
  exact (not_lt_of_ge ((threshold_strictAnti (mul_pos hx hm)).antitoneOn
    (show β ∈ Ioi 0 from hb) (show c x / (m x)^2 ∈ Ioi 0 from by
      change 0 < c x / (m x)^2
      positivity) hle)) (heq.trans_lt hbound)

theorem ScoreEnvelope.negative_at_zero (h : ScoreEnvelope k m c) (hb : 0 < β)
    (hx : 0 < x) (he : secantNumerator k m β x = 0) :
    deriv (secantNumerator k m β) x < 0 := by
  rw [(secantNumerator_hasDeriv (h.dk x hx.le) (h.dm x hx) β).deriv]
  have hl := (div_lt_iff₀ (sq_pos_of_pos (h.pos x hx))).mp (h.order_gt hb hx he)
  exact mul_neg_of_pos_of_neg (by positivity) (sub_neg.mpr hl)


theorem ScoreEnvelope.crossing (h : ScoreEnvelope k m c) (hb : 0 < β)
    (hx : 0 < x) (hxy : x < y) (he : secantNumerator k m β x ≤ 0) :
    secantNumerator k m β y < 0 := by
  apply neg_crossing_strict hxy _ he
  · exact fun z hz => h.negative_at_zero hb (hx.trans_le hz.1)
  · intro z hz
    have hz' := hx.trans_le hz.1
    exact (secantNumerator_hasDeriv (h.dk z hz'.le) (h.dm z hz') β).continuousAt.continuousWithinAt

theorem ScoreEnvelope.pair_sign (h : ScoreEnvelope k m c) (hb : 0 < β)
    (hx : 0 < x) (hxy : x < y) (he : gapSecant k β x = gapSecant k β y) :
    0 < secantNumerator k m β x ∧ secantNumerator k m β y < 0 := by
  have hc : ContinuousOn (gapSecant k β) (Icc x y) := by
    intro u hu
    have hu' := hx.trans_le hu.1
    exact (gapSecant_hasDeriv (h.dk u hu'.le) β hu').continuousAt.continuousWithinAt
  obtain ⟨z, hz, hz'⟩ := exists_deriv_eq_zero hxy hc he
  have hzp := hx.trans hz.1
  rw [(gapSecant_hasDeriv (h.dk z hzp.le) β hzp).deriv, div_eq_zero_iff] at hz'
  have hez := hz'.resolve_right (sq_pos_of_pos hzp).ne'
  exact ⟨lt_of_not_ge fun hn => (h.crossing hb hx hz.1 hn).ne hez,
    h.crossing hb hzp hz.2 hez.le⟩


theorem ScoreEnvelope.origin_tendsto (h : ScoreEnvelope k m c) (β : ℝ) :
    Tendsto (gapSecant k β) (𝓝[>] 0) (𝓝 (β * m 0)) := by
  have hD := ((h.dk 0 le_rfl).const_mul (-β)).exp.const_sub 1
  unfold gapSecant
  simpa only [h.zero, mul_zero, exp_zero, one_mul, sub_self, sub_zero, zero_add,
    neg_mul, neg_neg, smul_eq_mul, inv_mul_eq_div, gapSecant] using hD.tendsto_slope_zero_right

theorem ScoreEnvelope.above_origin (h : ScoreEnvelope k m c) (hb : 0 < β)
    (hx : 0 < x) (he : 0 ≤ secantNumerator k m β x) :
    β * m 0 < gapSecant k β x := by
  have hi : StrictMonoOn (gapSecant k β) (Ioc 0 x) := by
    apply strictMonoOn_of_deriv_pos (convex_Ioc _ _)
    · intro z hz
      exact (gapSecant_hasDeriv (h.dk z hz.1.le) β hz.1).continuousAt.continuousWithinAt
    rw [interior_Ioc]
    intro z hz
    rw [(gapSecant_hasDeriv (h.dk z hz.1.le) β hz.1).deriv]
    exact div_pos (lt_of_not_ge fun hn => not_lt_of_ge he (h.crossing hb hz.1 hz.2 hn))
      (sq_pos_of_pos hz.1)
  obtain ⟨y, hy, hyx⟩ := exists_between hx
  have hym : y ∈ Ioc (0 : ℝ) x := ⟨hy, hyx.le⟩
  refine lt_of_le_of_lt (le_of_tendsto (h.origin_tendsto β) ?_)
    (hi hym (right_mem_Ioc.mpr hx) hyx)
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hy)]
    with t ht hlt
  exact (hi ⟨ht, (lt_trans hlt hyx).le⟩ hym hlt).le


theorem ScoreEnvelope.critical_strict (h : ScoreEnvelope k m c) (hb : 0 < β)
    (hx : 0 < x) (he : deriv (gapSecant k β) x = 0) :
    deriv (deriv (gapSecant k β)) x < 0 := by
  have he' := he
  rw [(gapSecant_hasDeriv (h.dk x hx.le) β hx).deriv, div_eq_zero_iff] at he'
  have h0 := he'.resolve_right (sq_pos_of_pos hx).ne'
  have hd := secantNumerator_hasDeriv (h.dk x hx.le) (h.dm x hx) β
  have hl := h.negative_at_zero hb hx h0
  rw [hd.deriv] at hl
  have ha := (hd.div ((hasDerivAt_id' x).pow 2) (sq_pos_of_pos hx).ne')
  have heq : deriv (gapSecant k β) =ᶠ[𝓝 x]
      (fun t => secantNumerator k m β t / t^2) := by
    filter_upwards [lt_mem_nhds hx] with t ht
    exact (gapSecant_hasDeriv (h.dk t ht.le) β ht).deriv
  rw [(ha.congr_of_eventuallyEq heq).deriv, h0, zero_mul, sub_zero]
  exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hl (sq_pos_of_pos hx)) (by positivity)

end Selection
