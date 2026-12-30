import Power10Scalar
import Power10Moments

/-! Moment exclusion with a uniform gap for a smooth one-sided law.
The pointwise majorant is centered at the mean before integration. -/
noncomputable section
open Real MeasureTheory Set Filter ProbabilityTheory
open scoped Topology
namespace Selection


variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {a : ℝ} {w : ℝ → ℝ} {m q r : ℝ}

theorem Power10Law.affine (h : Power10Law μ a w)
    {f g j : ℝ → ℝ} (hf : Pg9 f) (hg : Pg9 g) (hj : Pg9 j) (A B C D : ℝ) :
    Pg9 (fun t => A*f t + B*g t + C*j t + D) ∧
    (∫ t, A*f t + B*g t + C*j t + D ∂μ) =
      A*(∫ t, f t ∂μ) + B*(∫ t, g t ∂μ) + C*(∫ t, j t ∂μ) + D := by
  refine ⟨((((Pg9.cn A).mul hf).add ((Pg9.cn B).mul hg)).add
    ((Pg9.cn C).mul hj)).add (Pg9.cn D),?_⟩
  have ia := (h.finite hf).const_mul A
  have ib := (h.finite hg).const_mul B
  have ic := (h.finite hj).const_mul C
  erw [integral_add ((ia.add ib).add ic) (integrable_const _),
    integral_add (ia.add ib) ic,integral_add ia ib,integral_mul_left,integral_mul_left,
    integral_mul_left,integral_const]
  simp

theorem Power10Law.positive (h : Power10Law μ a w)
    (he : (∫ t, millsL t ∂μ) = m) : 0 < m := by
  have hl := integral_mono_ae (integrable_const (millsL a)) (h.finite pg9_L)
    (h.support.mono fun t ht => millsL_strict.monotone ht)
  simp [integral_const,he] at hl
  exact (millsL_pos _).trans_le hl

set_option maxHeartbeats 1600000 in
theorem Power10Law.objective (h : Power10Law μ a w) (hs : Power10Slope a w)
    (he : (∫ t, millsL t ∂μ) = m) (h5 : m ≤ 5) (hcut : 3 ≤ m ∨ 2.3 ≤ a) :
    (∫ t, power10Obj m t ∂μ) ≤ 1.87 := by
  have hm := h.positive he
  let X := power10X a
  have hX : Pg9 X := power10_xpg a
  let d := m - millsL a
  have hd : (∫ t, X t ∂μ) = d := by
    change (∫ t, millsL t - millsL a ∂μ) = _
    rw [integral_sub (h.finite pg9_L) (integrable_const _),integral_const,he]
    simp [d]
  have hb := h.bounds hs
  change 0 ≤ (∫ t, X t ∂μ) ∧ (∫ t, X t ∂μ) ≤ 0.62 ∧
    (∫ t, (X t)^2 ∂μ) ≤ (∫ t, X t ∂μ) ∧
    (∫ t, (X t)^3 ∂μ) ≤ 1.305*(∫ t, (X t)^2 ∂μ) at hb
  rw [hd] at hb
  obtain ⟨hl,hu,h2,h3⟩ := hb
  obtain ⟨C,A,hc,hpt⟩ := power10_budget hl hu hm h5
  obtain ⟨hF,hI⟩ := h.affine (hX.pow 3) (hX.pow 2) hX
    m (3-3*m*d) (3*m*d^2-6*d+A) (-m*d^3+3*d^2+C-A*d)
  have hp : Pg9 (power10Obj m) :=
    (h.affine pg9_R pg9_Q pg9_L m (-3*m^2+3) (3*m^3-3*m) (3-m^4)).1
  refine le_trans (integral_mono_ae (h.finite hp) (h.finite hF) ?_) ?_
  · filter_upwards [h.support] with t ht
    have ht' := hpt t (hcut.imp_right fun ha => ha.trans ht)
    dsimp only [X,power10X,d]
    linarith only [ht']
  rw [hI,hd]
  have hcoeff : 0 ≤ m*1.305+(3-3*m*d) := by
    linarith only [mul_le_mul_of_nonneg_left hu hm.le,h5]
  linarith only [hc,mul_le_mul_of_nonneg_left h3 hm.le,mul_le_mul_of_nonneg_left h2 hcoeff]

theorem Power10Law.margin (h : Power10Law μ a w) (hs : Power10Slope a w)
    (he : (∫ t, millsL t ∂μ) = m) (hq : (∫ t, millsQ t ∂μ) = q)
    (hr : (∫ t, wr9R t ∂μ) = r) (h5 : m ≤ 5) (hcut : 3 ≤ m ∨ 2.3 ≤ a) :
    m * osc9D m q r + 2*(m^2-q-3/4)^2 ≤ -(1/200) := by
  have hi := h.objective hs he h5 hcut
  unfold power10Obj at hi
  rw [(h.affine pg9_R pg9_Q pg9_L m (-3*m^2+3) (3*m^3-3*m) (3-m^4)).2,hr,hq,he] at hi
  have hm := h.positive he
  have hj : m * osc9D m q r = m*r + m^2*q - 2*q^2 := by
    unfold osc9D
    field_simp
    ring
  linarith only [hj,hi]

theorem Power10Law.strict (h : Power10Law μ a w) (hs : Power10Slope a w)
    (he : (∫ t, millsL t ∂μ) = m) (hq : (∫ t, millsQ t ∂μ) = q)
    (hr : (∫ t, wr9R t ∂μ) = r) (h5 : m ≤ 5) (hcut : 3 ≤ m ∨ 2.3 ≤ a) :
    osc9D m q r < 0 := by
  by_contra! hn
  linarith only [h.margin hs he hq hr h5 hcut,sq_nonneg (m^2-q-3/4),
    mul_nonneg (h.positive he).le hn]

end Selection
