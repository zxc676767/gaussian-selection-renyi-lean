import Run18BinarySelect
import Run18BinaryUpper

/-! Single-group bound of the grouping lemma. The ambient space may
carry extra randomness. All zero-mass labels are allowed. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set
namespace Selection

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {n : ℕ} [NeZero n] {p : Fin n → ℝ} {Z : Fin n → Ω → ℝ}
    {s : Set Ω} {I : Ω → Fin n} {b : ℝ}

theorem bin18_single (hp : Law p) (hm : ∀ i, Measurable (Z i))
    (hi : iIndepFun (fun _ => inferInstance) Z μ)
    (hg : ∀ i, μ.map (Z i) = gaussianReal 0 1)
    (hs : MeasurableSet s) (hb : b ∈ Ioo (0:ℝ) 1) (he : (μ s).toReal = b)
    (hI : Measurable I) (hw : ∀ i, pickMass (μ.restrict s) I i = b * p i) :
    (∫ ω in s, Z (I ω) ω ∂μ) ≤ b * gaussianWidth p + bin18G b ∧
    (1 < (positiveSupport p).card →
      (∫ ω in s, Z (I ω) ω ∂μ) < b * gaussianWidth p + bin18G b) := by
  obtain ⟨r,hr⟩ := active_exists hp
  obtain ⟨a,ha⟩ := bin18_optimal hp hr hm hi hg
  have hz := (standardGaussianScores hg hi).1
  have hx : Integrable (bin18Face Z r a) μ := faceB_int hz r a
  letI : Nonempty ↥(positiveSupport p) := (Finset.card_pos.mp (support_pos hp)).to_subtype
  obtain ⟨hl,hu⟩ := bin18_upper hs hb he hx (fun i : ↥(positiveSupport p) => -a i)
    (bin18_face_dist hm hi hg hr a)
  rw [Fintype.card_coe] at hu
  have h := bin18_select hp hr hz hI hw a
  rw [ha,mul_sub]
  constructor
  · linarith only [h,hl]
  intro hcard
  linarith only [h,hu hcard]

end Selection
