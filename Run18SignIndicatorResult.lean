import Run18SignIndicatorDeriv
import Run18SignIndicatorBit
import Run18SignTaylorResult

/-! The product of the manuscript's derivative sign factors selects precisely the greatest candidate, with all repetitions retained. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

open Polynomial
variable {ι : Type*} {S : Finset ι} {f : ι → ℝ} {z : ℝ}

def signindicator18I (p : ℝ[X]) (M : ℕ) (z : ℝ) :=
  ∏ j ∈ Finset.range M, signindicator18Bit (signindicator18D p (j+1) z)

open Classical in
theorem signindicator18_result {i : ι} (hi : i ∈ S) (f : ι → ℝ) :
    signindicator18I (signtaylor18P S f) S.card (f i) =
      if ∀ k ∈ S, f k ≤ f i then 1 else 0 := by
  classical
  unfold signindicator18I
  by_cases h : ∀ k ∈ S, f k ≤ f i
  · rw [if_pos h]
    refine Finset.prod_eq_one fun j hj => ?_
    rw [signindicator18_bit,if_pos ((signindicator18_nonneg _ _ _).mpr
      ((signtaylor18_result hi f).mpr h j hj))]
  rw [if_neg h]
  have hn := mt (signtaylor18_result hi f).mp h
  push_neg at hn
  obtain ⟨j,hj,he⟩ := hn
  refine Finset.prod_eq_zero hj ?_
  rw [signindicator18_bit,if_neg (mt (signindicator18_nonneg _ _ _).mp he.not_le)]

end Selection
