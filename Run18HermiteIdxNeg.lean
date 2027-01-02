import Run18HermiteIdxIndex
import Run18HermiteMomExpand
import Mathlib.Data.Real.Sign

/-! Subtract negative nodes from positive nodes. A zero weight contributes neither to the count nor to the sign sum. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

open Polynomial
variable {ι : Type*} {S : Finset ι} {f g : ℝ → ℝ} {N : ℕ} {D : Finset ℝ}

theorem hermiteidx18_neg (S : Finset ι) (a : ι → ℝ) (g : ℝ → ℝ) (N : ℕ) :
    -hermitemom18Mat S a g N = hermitemom18Mat S a (fun x => -g x) N := by
  ext i j
  simp [hermitemom18Mat,hermitemom18H,Finset.sum_neg_distrib]

theorem hermiteidx18_sign (D : Finset ℝ) (g : ℝ → ℝ) :
    ((hermiteidx18Set D g).card : ℝ) - (hermiteidx18Set D (fun x => -g x)).card =
      ∑ x ∈ D, Real.sign (g x) := by
  have hc (f : ℝ → ℝ) : ((hermiteidx18Set D f).card : ℝ) =
      ∑ x ∈ D, if 0 < f x then (1 : ℝ) else 0 := by
    rw [← Finset.sum_filter]
    simp [hermiteidx18Set]
  rw [hc,hc,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  rcases lt_trichotomy (g x) 0 with h|h|h
  · simp [Real.sign_of_neg h,h,(not_lt.mpr h.le)]
  · simp [h]
  simp [Real.sign_of_pos h,h,(not_lt.mpr h.le)]

end Selection
