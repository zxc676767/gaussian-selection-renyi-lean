import Power10Gain
import Power10Mean

/-! Uniform strict inequality for the truncated power family whenever
the cutoff is at least 23/10 and the initial drift is nonnegative.
The proof uses polynomial Stein tests with rational sum-of-squares witnesses. -/
noncomputable section
open Real MeasureTheory Set Filter ProbabilityTheory
open scoped Topology
namespace Selection

set_option maxHeartbeats 1800000
theorem Power10Law.gain_moments {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {a x C k : ℝ} (h : Power10Law μ a (power10W x C k))
    (hc : 0 ≤ C) (hk : 1 ≤ k) (ha : 2.3 ≤ a)
    (hs : 0 ≤ millsL a-k*gaussianOmega (a-x)) :
    0 ≤ (∫ t, power10X a t ∂μ) ∧
    (∫ t, power10X a t ∂μ) ≤ 0.635 ∧
    (∫ t, (power10X a t)^2 ∂μ) ≤ (∫ t, power10X a t ∂μ) ∧
    (∫ t, (power10X a t)^3 ∂μ) ≤ 1.305*(∫ t, (power10X a t)^2 ∂μ) := by
  have hX := power10_xpg a
  have i1 := h.finite hX
  have i2 := h.finite (hX.pow 2)
  have i3 := h.finite (hX.pow 3)
  have hm1 := h.gain_test hc hk ha hs
    (M := fun _ => 1) (P := fun z => 0.5844-0.3327*z+0.0935*z^2)
    (N := fun z => 1*0.5844-2*0.3327*z+3*0.0935*z^2) (r := 0.635)
    ((Pg9.cn 1).mul (hX.sub (Pg9.cn 0.635)))
    power10_gdiff_1 (fun _ _ => zero_le_one) power10_gain_1
  have hm2 := h.gain_test hc hk ha hs
    (M := fun z => z) (P := fun z => 0.4346-0.1793*z+0.036*z^2)
    (N := fun z => 2*0.4346-3*0.1793*z+4*0.036*z^2) (r := 1)
    (hX.mul (hX.sub (Pg9.cn 1)))
    power10_gdiff_2 (fun _ hz => hz) power10_gain_2
  have hm3 := h.gain_test hc hk ha hs
    (M := fun z => z^2) (P := fun z => 0.3613-0.1222*z+0.0199*z^2)
    (N := fun z => 3*0.3613-4*0.1222*z+5*0.0199*z^2) (r := 1.305)
    ((hX.pow 2).mul (hX.sub (Pg9.cn 1.305)))
    power10_gdiff_3 (fun _ _ => sq_nonneg _) power10_gain_3
  have e2 : (fun t => power10X a t*(power10X a t-1)) =
      fun t => (power10X a t)^2-power10X a t := funext fun _ => by ring
  have e3 : (fun t => (power10X a t)^2*(power10X a t-1.305)) =
      fun t => (power10X a t)^3-1.305*(power10X a t)^2 := funext fun _ => by ring
  simp only [one_mul] at hm1
  rw [integral_sub i1 (integrable_const _),integral_const] at hm1
  rw [e2,integral_sub i2 i1] at hm2
  rw [e3,integral_sub i3 (i2.const_mul _),integral_mul_left] at hm3
  refine ⟨integral_nonneg_of_ae (h.support.mono fun t ht =>
    sub_nonneg.mpr (millsL_strict.monotone ht)),?_,sub_nonpos.mp hm2,sub_nonpos.mp hm3⟩
  simpa using sub_nonpos.mp hm1


theorem power10_peak_budget {d m : ℝ} (hd : 0 ≤ d) (hu : d ≤ 0.635)
    (hm : 0 < m) (h5 : m ≤ 5) :
    ∃ C A : ℝ,
      m*(1.305*d-3*d^2+2*d^3)+3*(d-d^2)+C ≤ 1.87 ∧
      ∀ t : ℝ, 3 ≤ m ∨ 2.3 ≤ t →
        power10Obj m t ≤ m*(millsL t-m)^3 + 3*(millsL t-m)^2 + (C+A*(millsL t-m)) := by
  rcases le_total d 0.62 with h|h
  · exact power10_budget hd h hm h5
  obtain ⟨C,A,hc,hp⟩ := power10_budget (d := 0.62) (by norm_num) le_rfl hm h5
  refine ⟨C,A,?_,hp⟩
  have h1 : 1.305-3*(d+0.62)+2*(d^2+d*0.62+0.62^2) ≤ 0 := by
    linarith only [h,hu,mul_le_mul_of_nonneg_right hu hd]
  have h2 := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr h) h1
  linarith only [hc,mul_nonpos_of_nonneg_of_nonpos hm.le h2,h,sq_nonneg (d-0.62)]

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {a x C k m q r : ℝ}
theorem Power10Law.peak_objective (h : Power10Law μ a (power10W x C k))
    (hc : 0 ≤ C) (hk : 1 ≤ k) (ha : 2.3 ≤ a) (hs : 0 ≤ millsL a-k*gaussianOmega (a-x))
    (he : (∫ t, millsL t ∂μ) = m) (h5 : m ≤ 5) :
    (∫ t, power10Obj m t ∂μ) ≤ 1.87 := by
  have hm := h.positive he
  let X := power10X a
  have hX : Pg9 X := power10_xpg a
  let d := m - millsL a
  have hd : (∫ t, X t ∂μ) = d := by
    change (∫ t, millsL t - millsL a ∂μ) = _
    rw [integral_sub (h.finite pg9_L) (integrable_const _),integral_const,he]
    simp [d]
  have hb := h.gain_moments hc hk ha hs
  change 0 ≤ (∫ t, X t ∂μ) ∧ (∫ t, X t ∂μ) ≤ 0.635 ∧
    (∫ t, (X t)^2 ∂μ) ≤ (∫ t, X t ∂μ) ∧
    (∫ t, (X t)^3 ∂μ) ≤ 1.305*(∫ t, (X t)^2 ∂μ) at hb
  rw [hd] at hb
  obtain ⟨hl,hu,h2,h3⟩ := hb
  obtain ⟨C,A,hc,hpt⟩ := power10_peak_budget hl hu hm h5
  obtain ⟨hF,hI⟩ := h.affine (hX.pow 3) (hX.pow 2) hX
    m (3-3*m*d) (3*m*d^2-6*d+A) (-m*d^3+3*d^2+C-A*d)
  have hp : Pg9 (power10Obj m) :=
    (h.affine pg9_R pg9_Q pg9_L m (-3*m^2+3) (3*m^3-3*m) (3-m^4)).1
  refine le_trans (integral_mono_ae (h.finite hp) (h.finite hF) ?_) ?_
  · filter_upwards [h.support] with t ht
    have ht' := hpt t (Or.inr (ha.trans ht))
    dsimp only [X,power10X,d]
    linarith only [ht']
  rw [hI,hd]
  have hcoeff : 0 ≤ m*1.305+(3-3*m*d) := by
    linarith only [mul_le_mul_of_nonneg_left hu hm.le,h5]
  linarith only [hc,mul_le_mul_of_nonneg_left h3 hm.le,mul_le_mul_of_nonneg_left h2 hcoeff]

theorem Power10Law.peak_margin (h : Power10Law μ a (power10W x C k))
    (hc : 0 ≤ C) (hk : 1 ≤ k) (ha : 2.3 ≤ a) (hs : 0 ≤ millsL a-k*gaussianOmega (a-x))
    (he : (∫ t, millsL t ∂μ) = m) (hq : (∫ t, millsQ t ∂μ) = q)
    (hr : (∫ t, wr9R t ∂μ) = r) (h5 : m ≤ 5) :
    m * osc9D m q r + 2*(m^2-q-3/4)^2 ≤ -(1/200) := by
  have hi := h.peak_objective hc hk ha hs he h5
  unfold power10Obj at hi
  rw [(h.affine pg9_R pg9_Q pg9_L m (-3*m^2+3) (3*m^3-3*m) (3-m^4)).2,hr,hq,he] at hi
  have hm := h.positive he
  have hj : m * osc9D m q r = m*r + m^2*q - 2*q^2 := by
    unfold osc9D
    field_simp
    ring
  linarith only [hj,hi]

theorem Power10Law.peak_strict (h : Power10Law μ a (power10W x C k))
    (hc : 0 ≤ C) (hk : 1 ≤ k) (ha : 2.3 ≤ a) (hs : 0 ≤ millsL a-k*gaussianOmega (a-x))
    (he : (∫ t, millsL t ∂μ) = m) (hq : (∫ t, millsQ t ∂μ) = q)
    (hr : (∫ t, wr9R t ∂μ) = r) (h5 : m ≤ 5) :
    osc9D m q r < 0 := by
  by_contra! hn
  linarith only [h.peak_margin hc hk ha hs he hq hr h5,sq_nonneg (m^2-q-3/4),
    mul_nonneg (h.positive he).le hn]


theorem power10_peak {x : ℝ} (hx : 0 ≤ x) {p : ℝ → ℝ}
    (hp : Monotone p) (hb : BddAbove (range p)) (hn : ∀ t, 0 ≤ p t)
    [IsProbabilityMeasure (osc9Measure x p)]
    {m q r : ℝ} (he : ∫ t, millsL t ∂osc9Measure x p = m)
    (hg : ∫ t, millsQ t ∂osc9Measure x p = q)
    (hr : ∫ t, wr9R t ∂osc9Measure x p = r)
    (hm : m ≤ 5) {C k a : ℝ} (hC : 0 < C) (hk : 1 ≤ k)
    (hd : ∀ᵐ t : ℝ, osc9Density x p t =
      (Ioi a).indicator (fun v => C*gaussianOmega v*gaussianPhi (v-x)^k) t)
    (ha : 2.3 ≤ a) (hc : 0 ≤ millsL a-k*gaussianOmega (a-x)) :
    osc9D m q r < 0 := by
  have h : Power10Law (osc9Measure x p) a (power10W x C k) :=
    power10_law hx hp hb hn hd
  exact h.peak_strict hC.le hk ha hc he hg hr hm

end Selection
