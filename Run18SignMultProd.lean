import Run18SignMultDeriv
import Mathlib.Data.Real.Sign

/-! Prefix products of the zero tests determine the multiplicity even for a constant list. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

open Polynomial
variable {ι : Type*} {S : Finset ι} {f : ι → ℝ} {z : ℝ}

def signmult18Term (p : ℝ[X]) (j : ℕ) (z : ℝ) :=
  ∏ k ∈ Finset.range j, (1 - (Real.sign (signindicator18D p (k+1) z))^2)

theorem signmult18_factorbit {w : ℝ} (hw : w ≠ 0) : 1 - (Real.sign w)^2 = 0 := by
  rcases lt_or_gt_of_ne hw with h|h
  · norm_num [Real.sign_of_neg h]
  norm_num [Real.sign_of_pos h]

theorem signmult18_term {i : ι} (hi : i ∈ S) (f : ι → ℝ) (j : ℕ) :
    signmult18Term (signtaylor18P S f) j (f i) =
      if j < signmult18Count S f (f i) then 1 else 0 := by
  unfold signmult18Term
  split
  next hj =>
    refine Finset.prod_eq_one fun k hk => ?_
    rw [signmult18_vanish S f (f i) (k+1) (lt_of_le_of_lt (Finset.mem_range.mp hk) hj)]
    norm_num
  next hj =>
    let r := signmult18Count S f (f i)
    have hr : 0 < r := Finset.card_pos.mpr ⟨i,Finset.mem_filter.mpr ⟨hi,rfl⟩⟩
    change ¬ j < r at hj
    refine Finset.prod_eq_zero (Finset.mem_range.mpr (show r-1 < j by omega)) ?_
    rw [Nat.sub_add_cancel hr]
    exact signmult18_factorbit (signmult18_first _ _ _)

end Selection
