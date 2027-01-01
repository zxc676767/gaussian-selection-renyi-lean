import Run18BarrierProfile
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! Integrating an exponential estimate for a left tail. -/
noncomputable section
open MeasureTheory Real Set Filter
namespace Selection

theorem value18_deficit {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ] {X : Ω → ℝ}
    (hi : Integrable X μ) {r : ℝ} (hr : 0 < r) (z : ℝ)
    (ht : ∀ u > (0:ℝ), (μ {x | X x < z-u}).toReal ≤ exp (-(r*u))) :
    (∫ x, max (z-X x) 0 ∂μ) ≤ 1/r := by
  have he : (∫ u in Ioi (0:ℝ), exp (-(r*u))) = 1/r := by
    simpa only [mul_zero,integral_exp_neg_Ioi_zero,smul_eq_mul,mul_one,one_div] using
      integral_comp_mul_left_Ioi (fun t => exp (-t)) 0 hr
  have hg : IntegrableOn (fun u => exp (-(r*u))) (Ioi 0) := by
    by_contra h
    exact (by positivity : (0:ℝ) < 1/r).ne ((integral_undef h).symm.trans he)
  have hf : Integrable (fun x => max (z-X x) 0) μ := ((integrable_const z).sub hi).pos_part
  rw [hf.integral_eq_integral_meas_lt (Eventually.of_forall fun _ => le_max_right _ _),←he]
  apply integral_mono_of_nonneg (Eventually.of_forall fun _ => ENNReal.toReal_nonneg) hg
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  change 0 < u at hu
  have heq : {x | u < max (z-X x) 0} = {x | X x < z-u} := by
    ext x
    simp only [mem_setOf_eq,lt_max_iff,not_lt.mpr hu.le,or_false]
    constructor <;> intro h <;> linarith only [h]
  change (μ {x | u < max (z-X x) 0}).toReal ≤ _
  rw [heq]
  exact ht u hu

end Selection
