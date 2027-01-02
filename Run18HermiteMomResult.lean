import Run18HermiteMomInterp
import Run18HermiteMomExpand
import Run18SignTiesFiber

/-! For the distinct values, evaluation is onto and the quadratic form has the diagonal weights given by value times multiplicity. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

open Polynomial
variable {ι : Type*} {S : Finset ι} {f g : ℝ → ℝ} {N : ℕ} {D : Finset ℝ}

theorem hermitemom18_right (hN : D.card ≤ N) :
    Function.RightInverse (hermitemom18Lift D N) (hermitemom18Eval D N) := by
  intro w
  exact funext fun x => hermitemom18_interp hN w x

theorem hermitemom18_diagonal (S : Finset ι) (a : ι → ℝ) (g : ℝ → ℝ) (v : Fin N → ℝ) :
    hermitemom18Q (hermitemom18Mat S a g N) v =
      ∑ z ∈ S.image a, (g z * (hermitemom18V v z)^2) * (signmult18Count S a z : ℝ) := by
  rw [hermitemom18_expand]
  exact (signties18_fiber S a (fun z => g z * (hermitemom18V v z)^2)).symm

theorem hermitemom18_result (S : Finset ι) (a : ι → ℝ) (g : ℝ → ℝ) (hN : (S.image a).card ≤ N) :
    (hermitemom18Mat S a g N).IsSymm ∧
    Function.Surjective (hermitemom18Eval (S.image a) N) ∧
    ∀ v : Fin N → ℝ, hermitemom18Q (hermitemom18Mat S a g N) v =
      ∑ z ∈ S.image a, (g z * (hermitemom18V v z)^2) * (signmult18Count S a z : ℝ) :=
  ⟨hermitemom18_symm _ _,(hermitemom18_right hN).surjective,hermitemom18_diagonal S a g⟩

end Selection
