import Run18RootMassResult
import Run18RootNextHit

/-! Weight the contribution of a zero-free interval by a function evaluated at the next zero. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

open MeasureTheory

variable {F g : ℝ → ℝ} {a c x : ℝ}

def rootnext18Weight (F g : ℝ → ℝ) (a x : ℝ) :=
  g (rootnext18At F x) * rootmass18Density F a 1 x

theorem rootnext18_unit (hc : ContinuousOn F (Ioo 0 1)) (ha : 0 ≤ a)
    (hb : c ≤ 1) (hac : a < c) (hne : ∀ t ∈ Ioo a c, F t ≠ 0) (w : ℝ) :
    rootmass18On (fun x => w * rootmass18Density F a c x) a c w := by
  obtain ⟨hi,he⟩ := rootmass18_unit hc ha hb hac hne
  refine ⟨hi.const_mul w,?_⟩
  rw [intervalIntegral.integral_const_mul,he,mul_one]

theorem rootnext18_front (hc : ContinuousOn F (Ioo 0 1)) (ha : 0 ≤ a)
    (hz : c ∈ Ioo a 1) (he : F c = 0) (hne : ∀ t ∈ Ioo a c, F t ≠ 0) (g : ℝ → ℝ) :
    rootmass18On (rootnext18Weight F g a) a c (g c) := by
  refine rootmass18_congr hz.1.le ?_ (rootnext18_unit hc ha hz.2.le hz.1 hne (g c))
  intro x hx
  rw [rootnext18Weight,rootnext18_hit hc ha hz he hne hx,
    rootmass18_left hc ha le_rfl hz he hx]

end Selection
