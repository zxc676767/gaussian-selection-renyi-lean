import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Algebra.Polynomial.Monic
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Tactic

/-! The monic polynomial of a finite indexed family keeps one factor per index, including every repeated value. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

open Polynomial
variable {ι : Type*} {S : Finset ι} {f : ι → ℝ} {z : ℝ}

def signtaylor18P (S : Finset ι) (f : ι → ℝ) : ℝ[X] :=
  ∏ i ∈ S, (X - C (f i))

theorem signtaylor18_monic (S : Finset ι) (f : ι → ℝ) : (signtaylor18P S f).Monic :=
  monic_prod_of_monic _ _ fun _ _ => monic_X_sub_C _

theorem signtaylor18_degree (S : Finset ι) (f : ι → ℝ) :
    (signtaylor18P S f).natDegree = S.card := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [signtaylor18P]
  | @insert i T hi ih =>
    have he : signtaylor18P (insert i T) f = (X-C (f i)) * signtaylor18P T f := by
      rw [signtaylor18P,Finset.prod_insert hi,signtaylor18P]
    rw [he,natDegree_mul (monic_X_sub_C _).ne_zero (signtaylor18_monic _ _).ne_zero,
      natDegree_X_sub_C,ih,Finset.card_insert_of_not_mem hi,Nat.add_comm]

theorem signtaylor18_zero {i : ι} (hi : i ∈ S) (f : ι → ℝ) :
    (signtaylor18P S f).eval (f i) = 0 := by
  rw [signtaylor18P,eval_prod]
  exact Finset.prod_eq_zero hi (by simp)

end Selection
