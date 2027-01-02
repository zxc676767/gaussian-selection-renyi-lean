import Orbit11Direct
import Run18ScaleSmoothResult
import Run18ScaleOriginResult
import Run18ScaleStrictResult

/-! Center the actual power profile at the prescribed entropy level, retaining all radial estimates. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

def scaleorbit18P (k l m : ℕ) (α h u d : ℝ) :=
  orbit11Power k l m α u d - exp ((1-α)*h)

def scaleorbit18E (k l m : ℕ) (α h u t : ℝ) :=
  scaleorbit18P k l m α h u (orbit11Lift t)

theorem scaleorbit18_smooth (H : Orbit11Shape k l m u) (ha : 1 < α) (h : ℝ) :
    ScaleSmooth18 (scaleorbit18P k l m α h u) := by
  unfold scaleorbit18P
  simp only [sub_eq_add_neg]
  exact scalesmooth18_add (scalesmooth18_result ha H.left H.right l u)
    (scalesmooth18_const _)

theorem scaleorbit18_limit (H : Orbit11Shape k l m u) (ha : 1 < α) (h : ℝ) :
    Tendsto (scaleorbit18P k l m α h u) atTop
      (𝓝 (exp ((1-α)*log k) - exp ((1-α)*h))) :=
  (H.power_limit ha).sub_const _

theorem scaleorbit18_zero (H : Orbit11Shape k l m u) (ha : 1 < α) (h : ℝ) :
    deriv (scaleorbit18P k l m α h u) 0 = 0 := by
  unfold scaleorbit18P
  rw [deriv_sub_const]
  exact scaleorigin18_result ha H.left H.right l u

theorem scaleorbit18_pos (H : Orbit11Shape k l m u) (ha : 1 < α) (h : ℝ) (hd : 0 < d) :
    0 < deriv (scaleorbit18P k l m α h u) d := by
  unfold scaleorbit18P
  rw [deriv_sub_const]
  exact scalestrict18_result H.left H.right l ha ⟨H.middle.le,H.bound.le⟩ hd

end Selection
