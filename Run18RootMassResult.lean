import Run18RootMassEmpty
import Run18RootMassIntegral
import Run18RootMassSplit

/-! Each zero-free interval contributes one unit. A cut at a zero adds the two subinterval integrals without any convention about the value at the cut. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

open MeasureTheory

variable {F : ℝ → ℝ} {a b c x y : ℝ}

theorem rootmass18_unit (hc : ContinuousOn F (Ioo 0 1)) (ha : 0 ≤ a) (hb : b ≤ 1)
    (hab : a < b) (hne : ∀ t ∈ Ioo a b, F t ≠ 0) :
    rootmass18On (rootmass18Density F a b) a b 1 := by
  apply rootmass18_congr (f := fun _ => (b-a)⁻¹) hab.le
    (fun _ hx => (rootmass18_empty hc ha hb hne hx).symm)
  refine ⟨intervalIntegrable_const,?_⟩
  rw [intervalIntegral.integral_const,smul_eq_mul,mul_inv_cancel₀ (sub_pos.mpr hab).ne']

theorem rootmass18_result (hc : ContinuousOn F (Ioo 0 1)) (ha : 0 ≤ a) (hb : b ≤ 1)
    (hz : c ∈ Ioo a b) (he : F c = 0) {v w : ℝ}
    (hl : rootmass18On (rootmass18Density F a c) a c v)
    (hr : rootmass18On (rootmass18Density F c b) c b w) :
    rootmass18On (rootmass18Density F a b) a b (v+w) := by
  apply rootmass18_add (c := c)
  · exact rootmass18_congr hz.1.le (fun _ hx =>
      (rootmass18_left hc ha hb hz he hx).symm) hl
  exact rootmass18_congr hz.2.le (fun _ hx =>
    (rootmass18_right hc ha hb hz he hx).symm) hr

end Selection
