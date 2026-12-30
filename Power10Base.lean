import Act9Power
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-! One-sided integration against a smooth kernel. The boundary test vanishes
at the finite cutoff and is nonnegative at every finite upper endpoint.
No derivative or moment of the density at infinity is required. -/
noncomputable section
open Real MeasureTheory Set Filter ProbabilityTheory
open scoped Topology
namespace Selection

open scoped ENNReal

structure Power10Law (μ : Measure ℝ) (a : ℝ) (w : ℝ → ℝ) : Prop where
  support : ∀ᵐ t ∂μ, a ≤ t
  finite : ∀ {g : ℝ → ℝ}, Pg9 g → Integrable g μ
  change : ∀ {g : ℝ → ℝ}, Pg9 g →
    IntegrableOn (fun t => w t * g t) (Ioi a) ∧
    (∫ t, g t ∂μ) = ∫ t in Ioi a, w t * g t

structure Power10Slope (a : ℝ) (w : ℝ → ℝ) : Prop where
  pos : ∀ t : ℝ, 0 ≤ w t
  drift : ∃ R : ℝ → ℝ, (∀ t, HasDerivAt w (-(w t)*R t) t) ∧
    ∀ t, a ≤ t → 1+(millsL t-millsL a) ≤ R t

variable {μ : Measure ℝ} {a x : ℝ} {w p : ℝ → ℝ}

theorem power10_law (hx : 0 ≤ x) (hp : Monotone p) (hb : BddAbove (range p))
    (hn : ∀ t, 0 ≤ p t)
    (he : ∀ᵐ t : ℝ, osc9Density x p t = (Ioi a).indicator w t) :
    Power10Law (osc9Measure x p) a w := by
  have hd : Measurable (osc9Density x p) := by
    have hc : Continuous gaussianPhi := continuous_iff_continuousAt.mpr
      fun t => (gaussianPhi_deriv t).continuousAt
    exact (pg9_w.1.mul (hc.comp (continuous_id.sub continuous_const))).measurable.mul hp.measurable
  refine ⟨?_,fun hg => hg.integral hx hp hn hb,?_⟩
  · apply (ae_withDensity_iff hd.real_toNNReal.coe_nnreal_ennreal).mpr
    filter_upwards [he] with t ht ht'
    by_contra! h
    rw [ht,indicator_of_not_mem (show t ∉ Ioi a from not_lt_of_ge h.le)] at ht'
    simp at ht'
  intro g hg
  have hi := (integrable_withDensity_iff_integrable_smul hd.real_toNNReal).mp
    (hg.integral hx hp hn hb)
  have hu : (fun t => (osc9Density x p t).toNNReal • g t) =ᵐ[volume]
      (Ioi a).indicator (fun t => w t * g t) := by
    filter_upwards [he] with t ht
    have hnn : 0 ≤ osc9Density x p t :=
      mul_nonneg (mul_pos (gaussianOmega_pos _) (gaussianPhi_pos _)).le (hn _)
    rw [NNReal.smul_def,smul_eq_mul,Real.coe_toNNReal _ hnn,ht]
    by_cases ha : t ∈ Ioi a
    · rw [indicator_of_mem ha,indicator_of_mem ha]
    rw [indicator_of_not_mem ha,indicator_of_not_mem ha,zero_mul]
  refine ⟨(integrable_indicator_iff measurableSet_Ioi).mp (hi.congr hu),?_⟩
  rw [osc9Measure,integral_withDensity_eq_integral_smul hd.real_toNNReal,
    integral_congr_ae hu,integral_indicator measurableSet_Ioi]

theorem power10_one_sided {g V d : ℝ → ℝ}
    (hg : Continuous g) (hi : IntegrableOn g (Ioi a))
    (hd : ∀ t, HasDerivAt V (d t) t) (he : V a = 0)
    (hn : ∀ t, a ≤ t → 0 ≤ V t) (hs : ∀ t, a ≤ t → d t+g t ≤ 0) :
    (∫ t in Ioi a, g t) ≤ 0 := by
  let F := fun b => V b + ∫ t in a..b, g t
  have hF (t : ℝ) : HasDerivAt F (d t+g t) t :=
    (hd t).add (intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable a t)
      (hg.stronglyMeasurableAtFilter _ _) hg.continuousAt)
  have hm : AntitoneOn F (Ici a) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici _)
      (fun t _ => (hF t).continuousAt.continuousWithinAt)
      (fun t _ => (hF t).differentiableAt.differentiableWithinAt)
    intro t ht
    rw [(hF t).deriv]
    exact hs t (interior_subset ht)
  apply le_of_tendsto (intervalIntegral_tendsto_integral_Ioi a hi tendsto_id)
  filter_upwards [eventually_ge_atTop a] with t ht
  have h := hm left_mem_Ici (mem_Ici.mpr ht) ht
  simp only [F,he,intervalIntegral.integral_same,zero_add] at h
  change (∫ r in a..t, g r) ≤ 0
  linarith only [h,hn t ht]

theorem Power10Law.test (h : Power10Law μ a w) (hs : Power10Slope a w)
    {f G D : ℝ → ℝ} (hf : Pg9 f)
    (hd : ∀ t, HasDerivAt G (D t) t) (he : G a = 0)
    (hn : ∀ t, a ≤ t → 0 ≤ G t)
    (hb : ∀ t, a ≤ t → f t ≤ G t * (1+(millsL t-millsL a)) - D t) :
    (∫ t, f t ∂μ) ≤ 0 := by
  obtain ⟨R,hR,hu⟩ := hs.drift
  have hc := continuous_iff_continuousAt.mpr fun t => (hR t).continuousAt
  obtain ⟨hi,hj⟩ := h.change hf
  rw [hj]
  refine power10_one_sided (hc.mul hf.1) hi (fun t => (hR t).mul (hd t)) ?_ ?_ ?_
  · simp [he]
  · exact fun t ht => mul_nonneg (hs.pos t) (hn t ht)
  intro t ht
  linarith only [mul_le_mul_of_nonneg_left (hb t ht) (hs.pos t),
    mul_le_mul_of_nonneg_left (hu t ht) (mul_nonneg (hs.pos t) (hn t ht))]

end Selection
