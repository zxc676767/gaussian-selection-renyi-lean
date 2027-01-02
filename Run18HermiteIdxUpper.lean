import Run18HermiteIdxIndex
import Run18HermiteMomExpand

/-! Evaluation on the positive-weight values is injective on any positive subspace. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

open Polynomial
variable {ι : Type*} {S : Finset ι} {f g : ℝ → ℝ} {N : ℕ} {D : Finset ℝ}

theorem hermiteidx18_upper (S : Finset ι) (a : ι → ℝ) (g : ℝ → ℝ)
    {r : ℕ} (hr : r ∈ hermiteidx18Dims (hermitemom18Mat S a g N)) :
    r ≤ (hermiteidx18Set (S.image a) g).card := by
  refine hermiteidx18_bound (hermitemom18Eval _ N) ?_ hr
  intro v hv
  rw [hermitemom18_expand]
  refine Finset.sum_nonpos fun i hi => ?_
  by_cases hg : 0 < g (a i)
  · have h : a i ∈ hermiteidx18Set (S.image a) g :=
      Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem a hi,hg⟩
    have he := congrFun hv ⟨a i,h⟩
    change hermitemom18V v (a i) = 0 at he
    simp [he]
  exact mul_nonpos_of_nonpos_of_nonneg (not_lt.mp hg) (sq_nonneg _)

end Selection
