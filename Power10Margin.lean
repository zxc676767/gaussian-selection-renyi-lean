import Power10Mean
import Power10Low

/-! Uniform margin for probability laws on a half-line. -/
noncomputable section
open Real MeasureTheory Set Filter ProbabilityTheory
open scoped Topology
namespace Selection

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {a : ℝ} {w : ℝ → ℝ} {m q r : ℝ}

set_option maxHeartbeats 1400000
theorem Power10Law.uniform_obj (h : Power10Law μ a w) (hs : Power10Slope a w)
    (he : (∫ t, millsL t ∂μ) = m) (hm' : m ≤ 6.3) (ha : 1 ≤ a) :
    (∫ t, power10Small m t ∂μ) ≤ 1.675 := by
  have hm := h.positive he
  let X := power10X a
  have hX : Pg9 X := power10_xpg a
  let d := m - millsL a
  have hd : (∫ t, power10X a t ∂μ) = d := by
    change (∫ t, millsL t - millsL a ∂μ) = _
    rw [integral_sub (h.finite pg9_L) (integrable_const _),integral_const,he]
    simp [d]
  have hl := (h.bounds hs).1.trans_eq hd
  have hu := hd.symm.trans_le (h.sharp_mean hs)
  have h2 := h.sharp_second hs
  have h3 := h.sharp_third hs
  have ht := h.tight_second hs
  rw [hd] at h2 ht
  obtain ⟨η,hη,hη',hs'⟩ := power10_adjusted hm.le hm' ha rfl hl hu
  obtain ⟨hF,hI⟩ := h.affine (hX.pow 3) (hX.pow 2) hX
    m (2.4-3*m*d) (3*m*d^2-4.8*d) (-m*d^3+2.4*d^2+1.675-power10Budget m d)
  have hp : Pg9 (power10Small m) :=
    (h.affine pg9_R pg9_Q pg9_L m (-3*m^2+2.4) (3*m^3-1.8*m) (2.4-0.6*m^2-m^4)).1
  have hE := (h.finite (power10_extra_pg a)).const_mul η
  refine le_trans (integral_mono_ae (h.finite hp) ((h.finite hF).add hE)
    (h.support.mono fun t hat => hs' t hat)) ?_
  change (∫ t, X t ∂μ) = d at hd
  erw [integral_add (h.finite hF) hE,hI,integral_mul_left,hd]
  have hm3 := mul_le_mul_of_nonneg_left h3 hm.le
  have hm2 := mul_le_mul_of_nonneg_left h2 (sub_nonneg.mpr hη')
  have hmt := mul_le_mul_of_nonneg_left ht hη
  unfold power10Budget X
  linarith only [hm3,hm2,hmt]

theorem Power10Law.uniform_margin (h : Power10Law μ a w) (hs : Power10Slope a w)
    (he : (∫ t, millsL t ∂μ) = m) (hq : (∫ t, millsQ t ∂μ) = q)
    (hr : (∫ t, wr9R t ∂μ) = r) (hm' : m ≤ 6.3) (ha : 1 ≤ a) :
    m * osc9D m q r + 2*(m^2-q-3/5)^2 ≤ -(1/200) := by
  have hi := h.uniform_obj hs he hm' ha
  unfold power10Small at hi
  rw [(h.affine pg9_R pg9_Q pg9_L m (-3*m^2+2.4) (3*m^3-1.8*m) (2.4-0.6*m^2-m^4)).2,hr,hq,he] at hi
  have hm := h.positive he
  have hj : m * osc9D m q r = m*r + m^2*q - 2*q^2 := by
    unfold osc9D
    field_simp
    ring
  linarith only [hj,hi]

theorem Power10Law.uniform_strict (h : Power10Law μ a w) (hs : Power10Slope a w)
    (he : (∫ t, millsL t ∂μ) = m) (hq : (∫ t, millsQ t ∂μ) = q)
    (hr : (∫ t, wr9R t ∂μ) = r) (hm' : m ≤ 6.3) (ha : 1 ≤ a) :
    osc9D m q r < 0 := by
  by_contra! hn
  linarith only [h.uniform_margin hs he hq hr hm' ha,sq_nonneg (m^2-q-3/5),
    mul_nonneg (h.positive he).le hn]

end Selection
