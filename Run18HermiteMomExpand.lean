import Run18HermiteMomForm

/-! The quadratic form of the moment matrix splits over all indices without a distinctness assumption. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

open Polynomial
variable {ι : Type*} {S : Finset ι} {f g : ℝ → ℝ} {N : ℕ} {D : Finset ℝ}

def hermitemom18Mat (S : Finset ι) (a : ι → ℝ) (g : ℝ → ℝ) (N : ℕ) :=
  hermitemom18H N fun j => ∑ i ∈ S, g (a i) * (a i)^j

theorem hermitemom18_expand (S : Finset ι) (a : ι → ℝ) (g : ℝ → ℝ) (v : Fin N → ℝ) :
    hermitemom18Q (hermitemom18Mat S a g N) v =
      ∑ i ∈ S, g (a i) * (hermitemom18V v (a i))^2 := by
  simp_rw [← hermitemom18_single]
  unfold hermitemom18Q hermitemom18Mat hermitemom18H
  dsimp only
  rw [Finset.sum_comm (s := S)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm (s := S)]
  exact Finset.sum_congr rfl fun j _ => by rw [Finset.sum_mul,Finset.sum_mul]

def hermitemom18Eval (D : Finset ℝ) (N : ℕ) : (Fin N → ℝ) →ₗ[ℝ] (D → ℝ) where
  toFun v x := hermitemom18V v x
  map_add' v w := by
    ext x
    simp [hermitemom18V,add_mul,Finset.sum_add_distrib]
  map_smul' c v := by
    ext x
    simp [hermitemom18V,mul_assoc,Finset.mul_sum]

theorem hermitemom18_apply (D : Finset ℝ) (v : Fin N → ℝ) (x : D) :
    hermitemom18Eval D N v x = hermitemom18V v x := rfl

end Selection
