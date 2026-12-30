import MergeLawFinal
import MergeLawProb
import Mathlib.Probability.IdentDistrib

/-! The maximum of a finite independent family, followed by both directions
of the merging lemma with its strict case. -/
noncomputable section
open Set MeasureTheory Filter ProbabilityTheory Real
namespace MergeLaw

variable {ι Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {F : ℝ → ℝ} {X : Ω → ℝ} {Y : ι → Ω → ℝ} {x : ι → ℝ} {z p : ℝ} {s : Finset ι}

def sampleMax (hs : s.Nonempty) (x : ι → ℝ) (Y : ι → Ω → ℝ) (ω : Ω) :=
  s.sup' hs (fun i => x i * Y i ω)

omit [IsProbabilityMeasure μ] in
theorem sampleMax_regular (hs : s.Nonempty) (hY : ∀ i, Sample F μ (Y i)) (x : ι → ℝ) :
    Measurable (sampleMax hs x Y) ∧ Integrable (sampleMax hs x Y) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => exact (Finset.not_nonempty_empty hs).elim
  | @insert i s _hi ih =>
    have hm : Measurable (fun ω => x i * Y i ω) := measurable_const.mul (hY i).meas
    have hI := (hY i).integrable.const_mul (x i)
    rcases s.eq_empty_or_nonempty with rfl|ht
    · exact ⟨hm,hI⟩
    have he : sampleMax hs x Y = (fun ω => x i * Y i ω) ⊔ sampleMax ht x Y := by
      ext ω
      exact Finset.sup'_insert ht _
    rw [he]
    exact ⟨hm.sup' (ih ht).1,hI.sup (ih ht).2⟩

theorem sampleMax_cdf (hs : s.Nonempty) (hY : ∀ i, Sample F μ (Y i))
    (hi : iIndepFun (fun _ => borel ℝ) Y μ) (hx : ∀ i, 0 ≤ x i)
    (t : ℝ) (ht : 0 < t) :
    (μ {ω | sampleMax hs x Y ω ≤ t}).toReal = maxLaw F s x t := by
  have he : {ω | sampleMax hs x Y ω ≤ t} = ⋂ i ∈ s, (Y i) ⁻¹' event (x i) t := by
    ext ω
    simp only [mem_setOf_eq,sampleMax,Finset.sup'_le_iff,mem_iInter,mem_preimage]
    exact forall_congr' fun i => forall_congr' fun _ => (event_iff (hx i) ht (Y i ω)).symm
  rw [he,hi.measure_inter_preimage_eq_mul s (sets := fun i => event (x i) t)
    (fun i _ => event_measurable (x i) t),ENNReal.toReal_prod]
  exact Finset.prod_congr rfl (fun i _ => (hY i).event_cdf (x i) t)

theorem sampleMax_stop (hs : s.Nonempty) (hY : ∀ i, Sample F μ (Y i))
    (hi : iIndepFun (fun _ => borel ℝ) Y μ) (hx : ∀ i, 0 ≤ x i) (hz : 0 ≤ z) :
    stopValue μ (sampleMax hs x Y) z = stop (maxLaw F s x) z := by
  obtain ⟨hm,hI⟩ := sampleMax_regular hs hY x
  exact stopValue_eq hm hI (sampleMax_cdf hs hY hi hx) hz

variable {Ω' : Type*} [MeasurableSpace Ω'] {ν : Measure Ω'} [IsProbabilityMeasure ν]
  {U V : Ω' → ℝ}

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] in
theorem Sample.of_identDistrib (hX : Sample F μ X) (hm : Measurable U)
    (hd : IdentDistrib X U μ ν) : Sample F ν U := by
  refine ⟨hm,hd.ae_snd (p := fun t => 0 < t) measurableSet_Ioi hX.pos,
    hd.integral_eq.symm.trans hX.mean,?_⟩
  intro t
  change (ν (U ⁻¹' Iic t)).toReal = F t
  rw [← hd.measure_mem_eq measurableSet_Iic]
  exact hX.cdf t

theorem lemma7_upper (hX : Sample F μ X) (hY : ∀ i, Sample F μ (Y i))
    (hi : iIndepFun (fun _ => borel ℝ) Y μ)
    (hU : Sample F ν U) (hV : Sample F ν V) (hUV : IndepFun U V ν)
    (hF : ∀ t, 0 < t → 0 < F t ∧ F t < 1)
    (hf : ConcaveOn ℝ univ (fun t => log (hazard F t))) (hp : 0 < p)
    (ha : ∀ a, 0 ≤ a → (∫ ω, max (a * U ω) (V ω) ∂ν) ≤ (1+a^p)^(1/p))
    (hs : s.Nonempty) (hx : ∀ i, 0 ≤ x i) (hz : 0 ≤ z) :
    stopValue μ (sampleMax hs x Y) z ≤ stopValue μ (fun ω => pnorm p s x * X ω) z ∧
    (StrictConcaveOn ℝ univ (fun t => log (hazard F t)) → 0 < z → twoPositive s x →
      stopValue μ (sampleMax hs x Y) z < stopValue μ (fun ω => pnorm p s x * X ω) z) := by
  rw [sampleMax_stop hs hY hi hx hz,hX.scaled_stop (pnorm_nonneg s p hx) hz]
  exact merge_upper (hX.law hF) hf hp
    (fun a ha0 => (binary_eq hU hV hUV ha0).trans_le (ha a ha0)) s hx hz

theorem lemma7_lower (hX : Sample F μ X) (hY : ∀ i, Sample F μ (Y i))
    (hi : iIndepFun (fun _ => borel ℝ) Y μ)
    (hU : Sample F ν U) (hV : Sample F ν V) (hUV : IndepFun U V ν)
    (hF : ∀ t, 0 < t → 0 < F t ∧ F t < 1)
    (hf : ConvexOn ℝ univ (fun t => log (hazard F t))) (hp : 0 < p)
    (ha : ∀ a, 0 ≤ a → (1+a^p)^(1/p) ≤ ∫ ω, max (a * U ω) (V ω) ∂ν)
    (hs : s.Nonempty) (hx : ∀ i, 0 ≤ x i) (hz : 0 ≤ z) :
    stopValue μ (fun ω => pnorm p s x * X ω) z ≤ stopValue μ (sampleMax hs x Y) z ∧
    (StrictConvexOn ℝ univ (fun t => log (hazard F t)) → 0 < z → twoPositive s x →
      stopValue μ (fun ω => pnorm p s x * X ω) z < stopValue μ (sampleMax hs x Y) z) := by
  rw [sampleMax_stop hs hY hi hx hz,hX.scaled_stop (pnorm_nonneg s p hx) hz]
  exact merge_lower (hX.law hF) hf hp
    (fun a ha0 => (ha a ha0).trans_eq (binary_eq hU hV hUV ha0).symm) s hx hz

end MergeLaw
