import Run18SignTaylorPoly
import Mathlib.Data.Real.Sign

/-! The factor in the greatest-root test is exactly the indicator of a nonnegative scalar. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

open Polynomial
variable {ι : Type*} {S : Finset ι} {f : ι → ℝ} {z : ℝ}

def signindicator18Bit (x : ℝ) := 1 + Real.sign x / 2 - (Real.sign x)^2 / 2

theorem signindicator18_bit (x : ℝ) :
    signindicator18Bit x = if 0 ≤ x then 1 else 0 := by
  rcases lt_trichotomy x 0 with hx|hx|hx
  · norm_num [signindicator18Bit,Real.sign_of_neg hx,hx.not_le]
  · rw [hx]
    norm_num [signindicator18Bit]
  norm_num [signindicator18Bit,Real.sign_of_pos hx,hx.le]

end Selection
