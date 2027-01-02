import Run18ScaleStrictBinary

/-! The positive derivative covers all positive radii, both endpoint directions, and every middle multiplicity. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

theorem scalestrict18_result (hk : 0 < k) (hm : 0 < m) (l : ℕ) (ha : 1 < α)
    (hu : u ∈ Icc (0:ℝ) 1) (hd : 0 < d) :
    0 < deriv (orbit11Power k l m α u) d := by
  letI : NeZero (k+l+m) := ⟨by omega⟩
  let B : Orbit11Block (k+l+m) k l m := Orbit11Block.canon (le_refl _)
  by_cases hl : 0 < l
  · exact upper17_radial B hk hl hm ha hu hd
  have e : l = 0 := by omega
  subst l
  exact scalestrict18_binary B hk hm ha hu hd

end Selection
