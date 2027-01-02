import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Tactic

/-! A lower bound on the gap ratio in terms of the missing mass of the first two groups. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

variable {a b c β K L M r : ℝ}

theorem anglebound18_power (hb : 0 < β) (hr : 0 < r) (hu : r ≤ 1) :
    min β 1 * (1-r) ≤ 1 - r^β := by
  rcases le_total β 1 with h|h
  · rw [min_eq_left h]
    have he := rpow_one_add_le_one_add_mul_self (by linarith : -1 ≤ r-1) hb.le h
    rw [show 1+(r-1) = r by ring] at he
    linarith
  rw [min_eq_right h,one_mul]
  exact sub_le_sub_left (by simpa using Real.rpow_le_rpow_of_exponent_ge hr hu h) _

theorem anglebound18_gap (hk : 0 < K) (ha : 1 ≤ (K+L)*a)
    (hb : 0 < b) (hh : b < a) (hs : K*a+L*b+M*c=1) :
    M*c < 1-b/a := by
  have hp := hb.trans hh
  have h₁ : b/a ≤ (K+L)*b := (div_le_iff₀ hp).mpr (by
    nlinarith [mul_le_mul_of_nonneg_right ha hb.le])
  have h₂ : (K+L)*b < K*a+L*b := by nlinarith [mul_lt_mul_of_pos_left hh hk]
  linarith

end Selection
