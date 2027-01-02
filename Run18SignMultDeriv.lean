import Run18SignMultFactor
import Run18SignIndicatorDeriv

/-! The count of equal scores is the index of the first nonzero derivative. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

open Polynomial
variable {ι : Type*} {S : Finset ι} {f : ι → ℝ} {z : ℝ}

theorem signmult18_vanish (S : Finset ι) (f : ι → ℝ) (z : ℝ) (j : ℕ)
    (hj : j < signmult18Count S f z) :
    signindicator18D (signtaylor18P S f) j z = 0 := by
  obtain ⟨q,_,he⟩ := signmult18_factor S f z
  rw [signindicator18_zero,he,coeff_X_pow_mul',if_neg hj.not_le]

theorem signmult18_first (S : Finset ι) (f : ι → ℝ) (z : ℝ) :
    signindicator18D (signtaylor18P S f) (signmult18Count S f z) z ≠ 0 := by
  obtain ⟨q,hq,he⟩ := signmult18_factor S f z
  rw [Ne,signindicator18_zero,he,coeff_X_pow_mul',if_pos le_rfl,Nat.sub_self]
  exact hq

end Selection
