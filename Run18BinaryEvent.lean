import SelectionDual
import RenyiLaw

/-! Event truncation and dual prices on a subprobability experiment. -/
noncomputable section
open MeasureTheory Set
namespace Selection

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {s : Set Ω} {n : ℕ} {p : Fin n → ℝ} {I : Ω → Fin n} {b : ℝ}

theorem bin18_prices [IsFiniteMeasure μ] (hi : Measurable I)
    (hm : ∀ i, pickMass μ I i = b * p i) (a : Fin n → ℝ) :
    (∫ ω, a (I ω) ∂μ) = b * ∑ i, p i * a i := by
  let F : Fin n → Ω → ℝ := fun i _ => a i
  change (∫ ω, F (I ω) ω ∂μ) = _
  rw [pickByFibers F I,integral_finset_sum,Finset.mul_sum]
  · apply Finset.sum_congr rfl
    intro i _
    rw [←mul_assoc,←hm i]
    exact integral_indicator_const (a i) (pickFiber hi i)
  · exact fun i _ => (integrable_const (a i)).indicator (pickFiber hi i)

theorem bin18_active [IsFiniteMeasure μ] (hp : Law p)
    (hm : ∀ i, pickMass μ I i = b * p i) :
    ∀ᵐ ω ∂μ, 0 < p (I ω) := by
  have h : ∀ᵐ ω ∂μ, ∀ i, I ω = i → 0 < p i := by
    apply ae_all_iff.mpr
    intro i
    rcases (hp.1 i).eq_or_lt with e|e
    · have hh := hm i
      rw [←e,mul_zero,pickMass] at hh
      have hz := ((ENNReal.toReal_eq_zero_iff _).mp hh).resolve_right (measure_ne_top _ _)
      apply ae_iff.mpr
      exact measure_mono_null (fun ω hw => by
        by_contra hn
        exact hw fun he => (hn he).elim) hz
    exact Filter.Eventually.of_forall fun _ _ => e
  exact h.mono fun _ hw => hw _ rfl

theorem bin18_event [IsProbabilityMeasure μ] (hs : MeasurableSet s)
    {X : Ω → ℝ} (hx : Integrable X μ) (z : ℝ) :
    (∫ ω in s, X ω ∂μ) ≤ (μ s).toReal * ((∫ ω, X ω ∂μ) + z) +
      ∫ ω, max (X ω - (∫ u, X u ∂μ) - z) 0 ∂μ := by
  let c := (∫ u, X u ∂μ) + z
  have hc : Integrable (s.indicator fun _ => c) μ := (integrable_const c).indicator hs
  have hq : Integrable (fun ω => max (X ω - (∫ u, X u ∂μ) - z) 0) μ :=
    ((hx.sub (integrable_const _)).sub (integrable_const _)).pos_part
  change _ ≤ (μ s).toReal * c + _
  have he : (∫ ω, s.indicator (fun _ => c) ω ∂μ) = (μ s).toReal * c :=
    integral_indicator_const c hs
  rw [←integral_indicator hs,←he,←integral_add hc hq]
  apply integral_mono (hx.indicator hs) (hc.add hq)
  intro ω
  rw [Pi.add_apply]
  by_cases h : ω ∈ s
  · rw [indicator_of_mem h,indicator_of_mem h]
    dsimp [c]
    linarith only [le_max_left (X ω - (∫ u, X u ∂μ) - z) 0]
  rw [indicator_of_not_mem h,indicator_of_not_mem h,zero_add]
  exact le_max_right _ _

end Selection
