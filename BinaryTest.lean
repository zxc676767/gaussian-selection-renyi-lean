import OddsExpectation
import OddsDerivative
import OddsLimits
import OddsShape

/-! Lemma 8 (Binary test). The hypotheses on the law can be weakened:
the proof uses the mean, nonnegativity, integrability and symmetry,
together with exactly the differentiability and sign hypotheses
on the binary expectation stated in the lemma. -/

noncomputable section
open MeasureTheory ProbabilityTheory Real Set
namespace BinaryTest

def model (A : ℝ → ℝ) (t : ℝ) : ℝ := (1 + t ^ (exponent A)) ^ (1 / exponent A)

def Below (A : ℝ → ℝ) : Prop :=
  (∀ t : ℝ, 0 ≤ t → A t ≤ model A t) ∧
  (∀ t : ℝ, 0 < t → t ≠ 1 → A t < model A t)

def Above (A : ℝ → ℝ) : Prop :=
  (∀ t : ℝ, 0 ≤ t → model A t ≤ A t) ∧
  (∀ t : ℝ, 0 < t → t ≠ 1 → model A t < A t)

variable {A : ℝ → ℝ}

theorem model_endpoints (h : regular A) (h0 : A 0 = 1) (hc : ContinuousAt A 0) :
    A 0 = model A 0 ∧ A 1 = model A 1 := by
  constructor
  · simp [model, zero_rpow (exponent_pos h h0 hc).ne', h0]
  · have he := gap_zero A
    have hl := (gap_negative_iff (p := exponent A) h 0).not.mp (not_lt.mpr he.ge)
    have hr := (gap_positive_iff (p := exponent A) h 0).not.mp (not_lt.mpr he.le)
    simpa only [model, exp_zero] using le_antisymm (le_of_not_gt hr) (le_of_not_gt hl)

theorem strict_from_gap (h : regular A) (hsym : ∀ t : ℝ, 0 < t → A t = t * A t⁻¹)
    (hp : 0 < exponent A) {P : ℝ → Prop}
    (hP : ∀ s, 0 < s → P (gap A (exponent A) s)) (t : ℝ) (ht : 0 < t) (hn : t ≠ 1) :
    P (gap A (exponent A) (log t)) := by
  rcases lt_or_gt_of_ne hn with hlt | hgt
  · rw [gap_even h hsym hp]
    exact hP _ (neg_pos.mpr (log_neg ht hlt))
  exact hP _ (log_pos hgt)


theorem increasing (h : regular A) (h0 : A 0 = 1) (hc : ContinuousAt A 0)
    (hsym : ∀ t : ℝ, 0 < t → A t = t * A t⁻¹)
    (hm : StrictMonoOn (fun s => odds A s / s) (Ioi 0)) :
    Below A ∧ (DifferentiableAt ℝ (odds A) 0 → deriv (odds A) 0 < exponent A) := by
  have hp := exponent_pos h h0 hc
  obtain ⟨hg, he⟩ := shape_mono hm (gap_continuous h _) (gap_zero A)
    (gap_tendsto h h0 hc hsym hp) (gap_sign h hp)
  have hs : ∀ t : ℝ, 0 < t → t ≠ 1 → A t < model A t := by
    intro t ht hn
    have ht' := strict_from_gap h hsym hp (P := fun z => z < 0) hg t ht hn
    simpa only [exp_log ht, model] using (gap_negative_iff h (log t)).mp ht'
  refine ⟨⟨?_, hs⟩, fun hd => ratio_derivative_lt (odds_zero h hsym) hd hm he⟩
  intro t ht
  obtain ⟨ha, hb⟩ := model_endpoints h h0 hc
  rcases ht.eq_or_lt with rfl | ht
  · exact ha.le
  by_cases hn : t = 1
  · subst t
    exact hb.le
  exact (hs t ht hn).le

theorem decreasing (h : regular A) (h0 : A 0 = 1) (hc : ContinuousAt A 0)
    (hsym : ∀ t : ℝ, 0 < t → A t = t * A t⁻¹)
    (hm : StrictAntiOn (fun s => odds A s / s) (Ioi 0)) :
    Above A := by
  have hp := exponent_pos h h0 hc
  obtain ⟨hg, _⟩ := shape_anti hm (gap_continuous h _) (gap_zero A)
    (gap_tendsto h h0 hc hsym hp) (gap_sign h hp)
  have hs : ∀ t : ℝ, 0 < t → t ≠ 1 → model A t < A t := by
    intro t ht hn
    have ht' := strict_from_gap h hsym hp (P := fun z => 0 < z) hg t ht hn
    simpa only [exp_log ht, model] using (gap_positive_iff h (log t)).mp ht'
  refine ⟨?_, hs⟩
  intro t ht
  obtain ⟨ha, hb⟩ := model_endpoints h h0 hc
  rcases ht.eq_or_lt with rfl | ht
  · exact ha.ge
  by_cases hn : t = 1
  · subst t
    exact hb.ge
  exact (hs t ht hn).le


/-- Lemma 8, with A defined as the expectation, including the two strict
comparisons, the endpoint equalities and the bound at the origin. -/
theorem lemma8 {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X Y : Ω → ℝ}
    (hx : Measurable X) (hy : Measurable Y) (hX : Integrable X μ) (hY : Integrable Y μ)
    (hpos : ∀ᵐ ω ∂μ, 0 ≤ Y ω) (hmean : (∫ ω, Y ω ∂μ) = 1)
    (hind : IndepFun X Y μ) (hlaw : μ.map X = μ.map Y)
    (h : regular (pairMean μ X Y)) :
    let A := pairMean μ X Y
    0 < exponent A ∧ (A 0 = model A 0 ∧ A 1 = model A 1) ∧
    (StrictMonoOn (fun s => odds A s / s) (Ioi 0) →
      Below A ∧ (DifferentiableAt ℝ (odds A) 0 → deriv (odds A) 0 < exponent A)) ∧
    (StrictAntiOn (fun s => odds A s / s) (Ioi 0) → Above A) := by
  have h0 := pairMean_zero (X := X) hpos hmean
  have hc := pairMean_continuousAt_zero hX hY
  have hs := pairMean_reciprocal hx hy hind hlaw
  exact ⟨exponent_pos h h0 hc, model_endpoints h h0 hc,
    increasing h h0 hc hs, decreasing h h0 hc hs⟩

end BinaryTest
