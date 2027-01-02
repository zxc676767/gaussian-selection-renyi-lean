import Run18TwinCellsResult

/-! The exact clipped deficit, set to one at absent sizes. Zero deficit is equivalent to membership among support winners. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

open MeasureTheory
variable {x y a b : ℝ} {i j r : ℕ} {s : Set ℝ}
variable {right : Bool} [NeZero n]

open Classical in
def twindeficit18D (n i : ℕ) (α h : ℝ) :=
  if List12Slot n h i then min 1 (list12Cost α h i - orbit11Answer false n α h) else 1

theorem twindeficit18_bounds (ha : 1 < α) (i : ℕ) (h : ℝ) :
    twindeficit18D n i α h ∈ Icc (0:ℝ) 1 := by
  rw [twindeficit18D]
  split
  next hs => exact ⟨le_min zero_le_one (sub_nonneg.mpr (hs.bound ha)),min_le_left _ _⟩
  exact ⟨zero_le_one,le_rfl⟩

theorem twindeficit18_zero (ha : 1 < α) (i : ℕ) (h : ℝ) :
    twindeficit18D n i α h = 0 ↔ i ∈ Orbit11Supports false n α h := by
  have he : i ∈ Orbit11Supports false n α h ↔ List12Win n α h i :=
    (orbit11_supports_iff ha).trans (list12_win_iff ha).symm
  rw [he,twindeficit18D]
  constructor
  · split
    next hs =>
      intro hx
      have hcost : list12Cost α h i = orbit11Answer false n α h := by
        rw [min_def] at hx
        split at hx
        · norm_num at hx
        exact sub_eq_zero.mp hx
      exact ⟨hs,fun _ ht => hcost.trans_le (ht.bound ha)⟩
    norm_num
  intro hw
  rw [if_pos hw.1,hw.value ha,sub_self,min_eq_right zero_le_one]

end Selection
