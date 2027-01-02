import Run18HermiteIdxIndex
import Run18HermiteIdxPad
import Run18HermiteMomExpand
import Run18HermiteMomInterp

/-! Lift arbitrary values on the positive nodes and zero on all others. Every nonzero such vector has strictly positive quadratic form. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

open Polynomial
variable {ι : Type*} {S : Finset ι} {f g : ℝ → ℝ} {N : ℕ} {D : Finset ℝ}

theorem hermiteidx18_lower (S : Finset ι) (a : ι → ℝ) (g : ℝ → ℝ)
    (hN : (S.image a).card ≤ N) :
    (hermiteidx18Set (S.image a) g).card ∈ hermiteidx18Dims (hermitemom18Mat S a g N) := by
  let D := S.image a
  let B := hermiteidx18Set D g
  have hb : B ⊆ D := Finset.filter_subset _ _
  refine ⟨(hermitemom18Lift D N).comp (hermiteidx18Pad D B),?_⟩
  intro w hw
  let v := hermiteidx18Pad D B w
  change 0 < hermitemom18Q _ (hermitemom18Lift D N v)
  rw [hermitemom18_expand]
  have he (x : ℝ) (hx : x ∈ D) :
      hermitemom18V (hermitemom18Lift D N v) x = v ⟨x,hx⟩ :=
    hermitemom18_interp hN v ⟨x,hx⟩
  apply Finset.sum_pos'
  · intro i hi
    by_cases hg : 0 < g (a i)
    · exact mul_nonneg hg.le (sq_nonneg _)
    have hx : a i ∈ D := Finset.mem_image_of_mem a hi
    have hn : a i ∉ B := fun h => hg (Finset.mem_filter.mp h).2
    rw [he _ hx,show v ⟨a i,hx⟩ = 0 from hermiteidx18_zero w _ hn]
    simp
  obtain ⟨x,hx,hn⟩ := hermiteidx18_witness hb hw
  obtain ⟨i,hi,ha⟩ := Finset.mem_image.mp x.property
  refine ⟨i,hi,?_⟩
  rw [ha,he _ x.property]
  exact mul_pos (Finset.mem_filter.mp hx).2 (sq_pos_of_ne_zero hn)

end Selection
