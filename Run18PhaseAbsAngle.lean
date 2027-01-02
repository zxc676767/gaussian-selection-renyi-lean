import Run18PhaseArcSmooth
import Mathlib.MeasureTheory.Integral.IntervalIntegral

/-! The arctangent phase acts as a bounded measurable multiplier. Multiplication by it preserves absolute integrability. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

variable {F G W g : ℝ → ℝ} {a b x z : ℝ} {upper : Bool}
open MeasureTheory

theorem phaseabs18_angle (hc : ContinuousOn F (Ioo 0 1)) (hd : ContinuousOn (deriv F) (Ioo 0 1))
    (hi : IntervalIntegrable G volume 0 1) :
    IntervalIntegrable (fun t => G t * phasearc18Theta F t) volume 0 1 := by
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one] at hi ⊢
  have hf : AEMeasurable F (volume.restrict (Ioo 0 1)) :=
    (hc.aestronglyMeasurable measurableSet_Ioo).aemeasurable
  have hg : AEMeasurable (deriv F) (volume.restrict (Ioo 0 1)) :=
    (hd.aestronglyMeasurable measurableSet_Ioo).aemeasurable
  have hθ : AEStronglyMeasurable (phasearc18Theta F) (volume.restrict (Ioo 0 1)) :=
    ((Real.continuous_arctan.measurable.comp_aemeasurable (hg.div hf)).div_const π).aestronglyMeasurable
  have hb : ∃ C, ∀ x, ‖phasearc18Theta F x‖ ≤ C := by
    refine ⟨1/2, fun x => ?_⟩
    rw [Real.norm_eq_abs]
    exact (abs_lt.mpr (phasearc18_bounds F x)).le
  have ht : IntegrableOn (fun x => phasearc18Theta F x * G x) (Ioo 0 1) := Integrable.bdd_mul hi hθ hb
  simpa only [mul_comm (phasearc18Theta F _)] using ht

end Selection
