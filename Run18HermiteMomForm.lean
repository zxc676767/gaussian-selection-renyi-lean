import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.LinearAlgebra.Matrix.Symmetric
import Mathlib.Tactic

/-! Hankel matrices and their quadratic forms use zero-based indices. Dimension zero is allowed. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

open Polynomial
variable {ι : Type*} {S : Finset ι} {f g : ℝ → ℝ} {N : ℕ} {D : Finset ℝ}

def hermitemom18H (N : ℕ) (μ : ℕ → ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  fun i j => μ (i.val + j.val)

def hermitemom18Q (A : Matrix (Fin N) (Fin N) ℝ) (v : Fin N → ℝ) :=
  ∑ i, ∑ j, A i j * v i * v j

def hermitemom18V (v : Fin N → ℝ) (x : ℝ) := ∑ i, v i * x ^ i.val

theorem hermitemom18_symm (N : ℕ) (μ : ℕ → ℝ) :
    (hermitemom18H N μ).IsSymm := by
  ext i j
  exact congrArg μ (Nat.add_comm j.val i.val)

theorem hermitemom18_single (w x : ℝ) (v : Fin N → ℝ) :
    hermitemom18Q (hermitemom18H N (fun j => w * x^j)) v =
      w * (hermitemom18V v x)^2 := by
  unfold hermitemom18Q hermitemom18H hermitemom18V
  rw [sq,Finset.sum_mul,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum,Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by dsimp only; rw [pow_add]; ring

end Selection
