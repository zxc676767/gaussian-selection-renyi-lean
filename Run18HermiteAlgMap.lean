import Run18SignIndicatorResult
import Mathlib.Algebra.MonoidAlgebra.Basic

/-! Multiplication in the monoid algebra encodes products of polynomial signs, including evaluations at zero. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

open Polynomial
variable {ι : Type*} {S : Finset ι} {f g : ℝ → ℝ} {N : ℕ} {D : Finset ℝ}

theorem hermitealg18_mul (x y : ℝ) :
    Real.sign (x*y) = Real.sign x * Real.sign y := by
  rcases lt_trichotomy x 0 with hx|hx|hx
  · rcases lt_trichotomy y 0 with hy|hy|hy
    · simp [Real.sign_of_neg hx,Real.sign_of_neg hy,Real.sign_of_pos (mul_pos_of_neg_of_neg hx hy)]
    · simp [hy]
    simp [Real.sign_of_neg hx,Real.sign_of_pos hy,Real.sign_of_neg (mul_neg_of_neg_of_pos hx hy)]
  · simp [hx]
  rcases lt_trichotomy y 0 with hy|hy|hy
  · simp [Real.sign_of_pos hx,Real.sign_of_neg hy,Real.sign_of_neg (mul_neg_of_pos_of_neg hx hy)]
  · simp [hy]
  simp [Real.sign_of_pos hx,Real.sign_of_pos hy,Real.sign_of_pos (mul_pos hx hy)]

abbrev HermiteAlg18 := MonoidAlgebra ℝ ℝ[X]

def hermitealg18Hom (z : ℝ) : ℝ[X] →* ℝ where
  toFun p := Real.sign (p.eval z)
  map_one' := by simp
  map_mul' p q := by simp [hermitealg18_mul]

def hermitealg18Eval (z : ℝ) : HermiteAlg18 →ₐ[ℝ] ℝ :=
  MonoidAlgebra.lift ℝ ℝ[X] ℝ (hermitealg18Hom z)

def hermitealg18Atom (p : ℝ[X]) := MonoidAlgebra.of ℝ ℝ[X] p

theorem hermitealg18_atom (z : ℝ) (p : ℝ[X]) :
    hermitealg18Eval z (hermitealg18Atom p) = Real.sign (p.eval z) := by
  rw [hermitealg18Eval,hermitealg18Atom,MonoidAlgebra.lift_of]
  rfl

end Selection
