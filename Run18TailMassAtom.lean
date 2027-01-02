import Run18GroupTangent
import Run18BandTestHead

/-! Linear minorants for arbitrary atoms, including zeros. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n : ℕ} {p : Fin n → ℝ} {j : Fin n} {x u h r m : ℝ}

theorem tailmass18_minor (hx : 0 ≤ x) (hu : 0 < u) (hr : 0 < r) :
    r^u*(x-u*r) ≤ x^(1+u) := by
  have ht := group18_tangent hx hr (lt_add_of_pos_right (1:ℝ) hu)
  rw [add_sub_cancel_left,rpow_add hr,rpow_one] at ht
  have hl := mul_nonneg (mul_nonneg hu.le (rpow_nonneg hr.le u)) hx
  linarith only [ht,hl]

theorem tailmass18_top (hx : 0 ≤ x) (hu : 0 < u) :
    1-(1+u)*(1-x) ≤ x^(1+u) := by
  have ht := group18_tangent hx zero_lt_one (lt_add_of_pos_right (1:ℝ) hu)
  rw [one_rpow,one_rpow] at ht
  linarith only [ht]

theorem tailmass18_major (hx : 0 ≤ x) (hh : x ≤ h) (hu : 0 < u) :
    x^(1+u) ≤ h^u*x := by
  rcases hx.eq_or_lt with hz|hp
  · rw [← hz,Real.zero_rpow (by positivity : 1+u ≠ 0),mul_zero]
  rw [rpow_add hp,rpow_one,mul_comm]
  exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hx hh hu.le) hx

end Selection
