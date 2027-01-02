import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

/-! Scalar estimates for the two terms of the radial power curvature. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

variable {p : ℝ → ℝ} {x a b C D : ℝ}

theorem scalepower18_factor (ha : 1 < α) (hb : 0 < b) (hu : b ≤ 1)
    (h : x^6 * |a| ≤ C) :
    x^6 * |a * α * b^(α-1)| ≤ C * α := by
  have hp : 0 ≤ α := by linarith
  rw [abs_mul,abs_of_nonneg (Real.rpow_nonneg hb.le _),← mul_assoc,abs_mul,abs_of_nonneg hp,
    ← mul_assoc]
  exact (mul_le_of_le_one_right (by positivity)
    (Real.rpow_le_one hb.le hu (sub_nonneg.mpr ha.le))).trans
      (mul_le_mul_of_nonneg_right h hp)

theorem scalepower18_add {v : ℝ} (ha : 1 < α) (hb : 0 < b)
    (h : x^6 * |a| ≤ C) (hv : x^6 * v^2 ≤ D * b) :
    x^6 * |a + (α-1) * (v^2 / b)| ≤ C + (α-1) * D := by
  have hn : 0 ≤ α-1 := sub_nonneg.mpr ha.le
  refine (mul_le_mul_of_nonneg_left (abs_add_le _ _) (by positivity : 0 ≤ x^6)).trans ?_
  rw [mul_add,abs_of_nonneg (by positivity : 0 ≤ (α-1) * (v^2 / b))]
  refine add_le_add h ?_
  rw [mul_left_comm,← mul_div_assoc]
  exact mul_le_mul_of_nonneg_left ((div_le_iff₀ hb).mpr hv) hn

end Selection
