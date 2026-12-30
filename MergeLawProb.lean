import MergeLawTail
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.Probability.Independence.Basic

/-! From independent positive random variables to the tail representation.
The CDF is used on the full real line, but tails only involve thresholds
strictly greater than zero. -/
noncomputable section
open Set MeasureTheory Filter ProbabilityTheory
namespace MergeLaw

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {F G : ℝ → ℝ} {X Y : Ω → ℝ} {z c t : ℝ}

def stopValue (μ : Measure Ω) (X : Ω → ℝ) (z : ℝ) :=
  ∫ ω, max (X ω - z) 0 ∂μ

theorem stop_shift (G : ℝ → ℝ) (z : ℝ) :
    stop G z = ∫ t in Ioi 0, 1-G (z+t) := by
  unfold stop
  rw [← integral_indicator (measurableSet_Ioi (a := z)),
    ← integral_add_left_eq_self z (μ := volume) (f := (Ioi z).indicator (fun t => 1-G t)),
    ← integral_indicator (measurableSet_Ioi (a := (0 : ℝ)))]
  apply integral_congr_ae
  filter_upwards with t
  simp only [indicator,mem_Ioi,lt_add_iff_pos_right]

theorem prob_bound (μ : Measure Ω) [IsProbabilityMeasure μ] (s : Set Ω) : μ s ≤ 1 :=
  (measure_mono (subset_univ s)).trans_eq measure_univ

theorem stopValue_eq (hm : Measurable X) (hi : Integrable X μ)
    (hcdf : ∀ t, 0 < t → (μ {ω | X ω ≤ t}).toReal = G t) (hz : 0 ≤ z) :
    stopValue μ X z = stop G z := by
  have hi' : Integrable (fun ω => max (X ω - z) 0) μ :=
    (hi.sub (integrable_const z)).sup (integrable_zero _ _ _)
  have hn : 0 ≤ᵐ[μ] (fun ω => max (X ω - z) 0) :=
    Eventually.of_forall (fun _ => le_max_right _ _)
  rw [stopValue,hi'.integral_eq_integral_meas_lt hn,stop_shift]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t ht
  have ht' : 0 < t := ht
  have he : {ω | t < max (X ω - z) 0} = {ω | X ω ≤ z+t}ᶜ := by
    ext ω
    simp only [mem_setOf_eq,mem_compl_iff,not_le,lt_max_iff,not_lt.mpr ht'.le,or_false]
    constructor <;> intro h <;> linarith
  dsimp only
  rw [he,measure_compl (measurableSet_le hm measurable_const) (measure_ne_top μ _),measure_univ,
    ENNReal.toReal_sub_of_le (prob_bound μ _) ENNReal.one_ne_top,(show (1 : ENNReal).toReal = 1 by simp),
    hcdf _ (add_pos_of_nonneg_of_pos hz ht')]

omit [IsProbabilityMeasure μ] in
theorem stopValue_zero (hn : 0 ≤ᵐ[μ] X) : stopValue μ X 0 = ∫ ω, X ω ∂μ := by
  apply integral_congr_ae
  filter_upwards [hn] with ω hω
  exact (congrArg (fun a => max a 0) (sub_zero (X ω))).trans (max_eq_left hω)

structure Sample (F : ℝ → ℝ) (μ : Measure Ω) (X : Ω → ℝ) : Prop where
  meas : Measurable X
  pos : ∀ᵐ ω ∂μ, 0 < X ω
  mean : (∫ ω, X ω ∂μ) = 1
  cdf : ∀ t, (μ {ω | X ω ≤ t}).toReal = F t

omit [IsProbabilityMeasure μ] in
theorem Sample.integrable (h : Sample F μ X) : Integrable X μ :=
  Integrable.of_integral_ne_zero (by rw [h.mean]; exact one_ne_zero)

theorem Sample.law (h : Sample F μ X) (hf : ∀ t, 0 < t → 0 < F t ∧ F t < 1) : Law F := by
  constructor
  · intro t u htu
    rw [← h.cdf,← h.cdf]
    exact ENNReal.toReal_mono (measure_ne_top μ _)
      (measure_mono (fun ω hω => le_trans (show X ω ≤ t from hω) htu))
  · intro t; rw [← h.cdf]; exact ENNReal.toReal_nonneg
  · intro t; rw [← h.cdf,← (show (1 : ENNReal).toReal = 1 by simp)]
    exact ENNReal.toReal_mono ENNReal.one_ne_top (prob_bound μ _)
  · exact hf
  rw [← stopValue_eq h.meas h.integrable (fun t _ => h.cdf t) le_rfl,
    stopValue_zero (h.pos.mono fun _ hx => hx.le),h.mean]

def event (c t : ℝ) : Set ℝ := if c = 0 then univ else Iic (t/c)

theorem event_measurable (c t : ℝ) : MeasurableSet (event c t) := by
  unfold event
  split
  · exact MeasurableSet.univ
  exact measurableSet_Iic

theorem event_iff (hc : 0 ≤ c) (ht : 0 < t) (v : ℝ) :
    v ∈ event c t ↔ c*v ≤ t := by
  rcases hc.eq_or_lt with rfl|hc
  · simp [event,ht.le]
  rw [event,if_neg hc.ne',mem_Iic,le_div_iff₀ hc,mul_comm]

theorem Sample.event_cdf (h : Sample F μ X) (c t : ℝ) :
    (μ (X ⁻¹' event c t)).toReal = scaled F c t := by
  by_cases hc : c = 0
  · simp [event,scaled,hc]
  rw [event,if_neg hc,scaled,if_neg hc]
  exact h.cdf _

theorem Sample.scaled_stop (h : Sample F μ X) (hc : 0 ≤ c) (hz : 0 ≤ z) :
    stopValue μ (fun ω => c*X ω) z = stop (scaled F c) z := by
  apply stopValue_eq (measurable_const.mul h.meas) (h.integrable.const_mul c) _ hz
  intro t ht
  rw [← h.event_cdf]
  congr 2
  ext ω
  exact (event_iff hc ht (X ω)).symm

theorem binary_eq (h : Sample F μ X) (k : Sample F μ Y) (hi : IndepFun X Y μ)
    (hc : 0 ≤ c) : binary F c = ∫ ω, max (c*X ω) (Y ω) ∂μ := by
  let M := fun ω => max (c*X ω) (Y ω)
  have hm : Measurable M := (measurable_const.mul h.meas).max k.meas
  have hint : Integrable M μ := (h.integrable.const_mul c).sup k.integrable
  have hn : 0 ≤ᵐ[μ] M := k.pos.mono fun _ hy => hy.le.trans (le_max_right _ _)
  have he (t : ℝ) (ht : 0 < t) :
      (μ {ω | M ω ≤ t}).toReal = (scaled F c * scaled F 1) t := by
    have he' : {ω | M ω ≤ t} = (X ⁻¹' event c t) ∩ (Y ⁻¹' event 1 t) := by
      ext ω
      simp only [M,mem_setOf_eq,max_le_iff,mem_inter_iff,mem_preimage,
        event_iff hc ht,event_iff zero_le_one ht,one_mul]
    rw [he',hi.measure_inter_preimage_eq_mul (event c t) (event 1 t)
      (event_measurable _ _) (event_measurable _ _),
      ENNReal.toReal_mul,h.event_cdf,k.event_cdf]
    rfl
  exact (stopValue_eq hm hint he le_rfl).symm.trans (stopValue_zero hn)

end MergeLaw
