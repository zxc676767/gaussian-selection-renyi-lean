import Run18AngleFloorResult

/-! The row cutoff is positive, at most one half, and antitone in the support bound. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

theorem anglecut18_unit (ha : 1 < α) (r : ℕ) :
    anglefloor18Cut α r ∈ Ioo (0:ℝ) 1 := by
  have hu := lt_min (sub_pos.mpr ha) zero_lt_one
  have hf := gaussianPhi_pos (-(2 * rankU (α-1)))
  have hv := gaussianPhi_lt_one (-(2 * rankU (α-1)))
  unfold anglefloor18Cut anglefloor18P
  refine ⟨by positivity,?_⟩
  have hh := pow_le_one₀ hf.le hv.le (n := r-1)
  apply lt_of_le_of_lt (mul_le_of_le_one_left (by positivity) (min_le_right _ _))
  linarith

theorem anglecut18_anti (ha : 1 < α) : Antitone (anglefloor18Cut α) := by
  intro s r h
  unfold anglefloor18Cut anglefloor18P
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (pow_le_pow_of_le_one (gaussianPhi_pos _).le (gaussianPhi_lt_one _).le
      (Nat.sub_le_sub_right h 1)) (by norm_num)) (le_min (sub_nonneg.mpr ha.le) zero_le_one)

end Selection
