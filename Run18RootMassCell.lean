import Orbit11Hit

/-! Measure the interval of nonzero points that can be joined to the test point without meeting an interior zero. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

open MeasureTheory

variable {F : ℝ → ℝ} {a b c x y : ℝ}

def rootmass18Cell (F : ℝ → ℝ) (a b x : ℝ) :=
  orbit11Length fun y => y ∈ Ioo a b ∧ F y ≠ 0 ∧ ¬ 0 < orbit11Trim F (min x y) (max x y)

def rootmass18Density (F : ℝ → ℝ) (a b x : ℝ) :=
  (rootmass18Cell F a b x)⁻¹

theorem rootmass18_clear (hc : ContinuousOn F (Ioo 0 1))
    (hx : x ∈ Ioo (0:ℝ) 1) (hy : y ∈ Ioo (0:ℝ) 1)
    (hz : ¬ 0 < orbit11Trim F (min x y) (max x y))
    (hfc : F c = 0) (hxc : x < c) (hcy : c < y) : False :=
  hz ((orbit11_hit hc (le_min hx.1.le hy.1.le) (max_le hx.2.le hy.2.le)).mpr
    ⟨c,⟨(min_le_left x y).trans_lt hxc,hcy.trans_le (le_max_right x y)⟩,hfc⟩)

end Selection
