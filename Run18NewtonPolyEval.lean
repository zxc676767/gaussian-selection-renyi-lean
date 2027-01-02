import Run18NewtonPolyStep

/-! Evaluate Newton's identities for a finite indexed family. Equal values at different indices remain distinct summands. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

open Polynomial
variable {ι : Type*} {S : Finset ι} {N : ℕ}

variable [Fintype ι]

def newtonpoly18E (f : ι → ℝ) (k : ℕ) : ℝ :=
  MvPolynomial.aeval f (MvPolynomial.esymm ι ℝ k)

def newtonpoly18Power (f : ι → ℝ) (j : ℕ) : ℝ := ∑ i, (f i)^j

theorem newtonpoly18_zero (f : ι → ℝ) : newtonpoly18E f 0 = 1 := by
  rw [newtonpoly18E,MvPolynomial.esymm_zero,map_one]

theorem newtonpoly18_eval (f : ι → ℝ) (k : ℕ) :
    newtonpoly18Step (newtonpoly18Power f) (newtonpoly18E f) k = newtonpoly18E f k := by
  classical
  rw [newtonpoly18Step]
  split
  next h => rw [h,newtonpoly18_zero]
  next h =>
    rw [div_eq_iff (by exact_mod_cast h : (k : ℝ) ≠ 0),mul_comm (newtonpoly18E f k)]
    have he := congrArg (MvPolynomial.aeval f)
      (MvPolynomial.mul_esymm_eq_sum ι ℝ k)
    simp only [map_mul,map_natCast,map_sum,map_pow,map_neg,map_one,MvPolynomial.psum,
      MvPolynomial.aeval_X] at he
    exact he.symm

end Selection
