import Orbit11Extract

/-! The first zero strictly to the right of a test point can be recovered from lengths of intervals with no interior zero. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

open MeasureTheory

variable {F g : ℝ → ℝ} {a c x : ℝ}

def rootnext18At (F : ℝ → ℝ) (x : ℝ) :=
  orbit11Length fun y => ¬ 0 < orbit11Trim F x y

theorem rootnext18_hit (hc : ContinuousOn F (Ioo 0 1)) (ha : 0 ≤ a)
    (hz : c ∈ Ioo a 1) (he : F c = 0)
    (hne : ∀ t ∈ Ioo a c, F t ≠ 0) (hx : x ∈ Ioo a c) :
    rootnext18At F x = c := by
  apply orbit11_cut_except (orbit11_interior ha le_rfl hz)
  · intro y hy hyc ht
    obtain ⟨t,ht',hf⟩ := (orbit11_hit hc (ha.trans hx.1.le) hy.2.le).mp ht
    exact hne t ⟨hx.1.trans ht'.1,ht'.2.trans hyc⟩ hf
  intro y hy h
  exact le_of_not_gt fun hcy => h ((orbit11_hit hc (ha.trans hx.1.le) hy.2.le).mpr
    ⟨c,⟨hx.2,hcy⟩,he⟩)

end Selection
