import Run18BinaryEvent
import Run18BinarySupport

/-! A priced bound for the contribution on a measurable event. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set
namespace Selection

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {n : ℕ} [NeZero n] {p : Fin n → ℝ} {r : Fin n → Fin n} {Z : Fin n → Ω → ℝ}
    {s : Set Ω} {I : Ω → Fin n} {b : ℝ}

theorem bin18_select (hp : Law p) (hr : Active p r)
    (hz : ∀ i, Integrable (Z i) μ) (hI : Measurable I)
    (hw : ∀ i, pickMass (μ.restrict s) I i = b * p i) (a : Fin n → ℝ) :
    (∫ ω in s, Z (I ω) ω ∂μ) + b * ∑ i, p i * a i ≤
      ∫ ω in s, bin18Face Z r a ω ∂μ := by
  have hk : Integrable (fun ω => a (I ω)) μ :=
    pickIntegrable (Z := fun i _ => a i) (fun i => integrable_const (a i)) hI
  have hx : Integrable (bin18Face Z r a) μ := faceB_int hz r a
  rw [← bin18_prices hI hw a,←integral_add (pickIntegrable hz hI).integrableOn hk.integrableOn]
  apply integral_mono_ae (shiftedIntegrable hz hI a).integrableOn hx.integrableOn
  filter_upwards [bin18_active hp hw] with ω hω
  have h := le_topValue (fun i => Z (r i) ω + a (r i)) (I ω)
  rw [hr.2 _ hω] at h
  exact h

end Selection
