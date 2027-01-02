import Run18RootNextWeight
import Run18RootNextEnd

/-! Peeling off the least zero extracts its weight. A final zero-free interval contributes the endpoint weight. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

open MeasureTheory

variable {F g : ℝ → ℝ} {a c x : ℝ}

theorem rootnext18_final (hc : ContinuousOn F (Ioo 0 1)) (ha : 0 ≤ a) (h : a < 1)
    (hne : ∀ t ∈ Ioo a 1, F t ≠ 0) (g : ℝ → ℝ) :
    rootmass18On (rootnext18Weight F g a) a 1 (g 1) := by
  refine rootmass18_congr h.le ?_ (rootnext18_unit hc ha le_rfl h hne (g 1))
  intro x hx
  rw [rootnext18Weight,rootnext18_end hc ha hne hx]

theorem rootnext18_result (hc : ContinuousOn F (Ioo 0 1)) (ha : 0 ≤ a)
    (hz : c ∈ Ioo a 1) (he : F c = 0) (hne : ∀ t ∈ Ioo a c, F t ≠ 0)
    {w : ℝ} (hr : rootmass18On (rootnext18Weight F g c) c 1 w) :
    rootmass18On (rootnext18Weight F g a) a 1 (g c+w) := by
  refine rootmass18_add (rootnext18_front hc ha hz he hne g)
    (rootmass18_congr hz.2.le ?_ hr)
  intro x hx
  rw [rootnext18Weight,rootnext18Weight,rootmass18_right hc ha le_rfl hz he hx]

end Selection
