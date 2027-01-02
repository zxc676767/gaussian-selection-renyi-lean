import Run18HermiteMomForm
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.Constructions

/-! The positive index is the greatest dimension of a subspace on which the quadratic form is positive definite. The finite maximum is proved below for the matrices in use. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

open Polynomial
variable {ι : Type*} {S : Finset ι} {f g : ℝ → ℝ} {N : ℕ} {D : Finset ℝ}

def hermiteidx18Dims (A : Matrix (Fin N) (Fin N) ℝ) : Set ℕ :=
  {r | ∃ F : (Fin r → ℝ) →ₗ[ℝ] (Fin N → ℝ),
    ∀ v, v ≠ 0 → 0 < hermitemom18Q A (F v)}

def hermiteidx18Pos (A : Matrix (Fin N) (Fin N) ℝ) : ℕ :=
  sSup (hermiteidx18Dims A)

def hermiteidx18Sig (A : Matrix (Fin N) (Fin N) ℝ) : ℝ :=
  (hermiteidx18Pos A : ℝ) - (hermiteidx18Pos (-A) : ℝ)

def hermiteidx18Set (D : Finset ℝ) (g : ℝ → ℝ) := D.filter fun x => 0 < g x

theorem hermiteidx18_bound {A : Matrix (Fin N) (Fin N) ℝ}
    (E : (Fin N → ℝ) →ₗ[ℝ] (D → ℝ))
    (he : ∀ v, E v = 0 → hermitemom18Q A v ≤ 0)
    {r : ℕ} (hr : r ∈ hermiteidx18Dims A) : r ≤ D.card := by
  obtain ⟨F,hF⟩ := hr
  have hi : Function.Injective (E.comp F) := by
    apply (injective_iff_map_eq_zero (E.comp F)).mpr
    intro v hv
    by_contra h
    exact (hF v h).not_le (he (F v) hv)
  simpa using LinearMap.finrank_le_finrank_of_injective hi

end Selection
