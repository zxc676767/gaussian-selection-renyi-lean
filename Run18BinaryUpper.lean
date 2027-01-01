import Run18BinaryCompare
import Run18BinaryEvent

/-! A strict upper bound on the contribution to the mean for every event of
prescribed probability, with no independence required of that event. -/
noncomputable section
open MeasureTheory Set
namespace Selection

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {s : Set Ω} {b : ℝ}

theorem bin18_upper {ι : Type*} [Fintype ι] [Nonempty ι]
    (hs : MeasurableSet s) (hb : b ∈ Ioo (0:ℝ) 1) (he : (μ s).toReal = b)
    {X : Ω → ℝ} (hx : Integrable X μ) (a : ι → ℝ)
    (hd : ∀ t, (μ {ω | X ω < t}).toReal = ∏ i, gaussianPhi (t+a i)) :
    (∫ ω in s, X ω ∂μ) ≤ b * (∫ ω, X ω ∂μ) + bin18G b ∧
    (1 < Fintype.card ι → (∫ ω in s, X ω ∂μ) < b * (∫ ω, X ω ∂μ) + bin18G b) := by
  obtain ⟨z,hz⟩ := bin18_contact hb
  have ht := bin18_event hs hx z
  rw [he,mul_add,add_assoc] at ht
  obtain ⟨hl,hr⟩ := bin18_compare hx a hd z
  rw [←hz]
  exact ⟨ht.trans (add_le_add_left (add_le_add_left hl _) _),
    fun h => ht.trans_lt (add_lt_add_left (add_lt_add_left (hr h) _) _)⟩

end Selection
