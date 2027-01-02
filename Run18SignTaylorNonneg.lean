import Run18SignTaylorPoly

/-! The shift by an upper bound makes every linear factor coefficientwise nonnegative, including factors that vanish at the shift. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

open Polynomial
variable {ι : Type*} {S : Finset ι} {f : ι → ℝ} {z : ℝ}

theorem signtaylor18_nonneg (h : ∀ i ∈ S, f i ≤ z) (j : ℕ) :
    0 ≤ (taylor z (signtaylor18P S f)).coeff j := by
  classical
  induction S using Finset.induction_on generalizing j with
  | empty =>
    simp only [signtaylor18P,Finset.prod_empty,taylor_one,coeff_one,coeff_C]
    split <;> norm_num
  | @insert i T hi ih =>
    have hz := sub_nonneg.mpr (h i (Finset.mem_insert_self i T))
    have he : signtaylor18P (insert i T) f = (X-C (f i)) * signtaylor18P T f := by
      rw [signtaylor18P,Finset.prod_insert hi,signtaylor18P]
    have hl : taylor z (X-C (f i)) = X+C (z-f i) := by
      rw [map_sub,taylor_X,taylor_C,map_sub,add_sub_assoc]
    rw [he,taylor_mul,hl,coeff_mul]
    apply Finset.sum_nonneg
    intro q _
    apply mul_nonneg _ (ih (fun k hk => h k (Finset.mem_insert_of_mem hk)) q.2)
    rw [coeff_add,coeff_X,coeff_C]
    split_ifs <;> positivity

end Selection
