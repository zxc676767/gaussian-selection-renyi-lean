import Run18PivotFormProjection
import Run18HermiteMomForm
import Mathlib.LinearAlgebra.Matrix.BilinearForm

/-! Symmetrization leaves quadratic values unchanged. This avoids a separate test on the input matrix. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

def pivotsig18B (A : Matrix (Fin n) (Fin n) ℝ) : PivotForm18 n :=
  (1/2 : ℝ) • (Matrix.toBilin' A + LinearMap.flip (Matrix.toBilin' A))

theorem pivotsig18_apply (A : Matrix (Fin n) (Fin n) ℝ) (x y : Fin n → ℝ) :
    pivotsig18B A x y = (1/2 : ℝ) * (Matrix.toBilin' A x y + Matrix.toBilin' A y x) :=
  rfl

theorem pivotsig18_sym (A : Matrix (Fin n) (Fin n) ℝ) : PivotForm18Sym (pivotsig18B A) := by
  intro x y
  rw [pivotsig18_apply,pivotsig18_apply,add_comm]

theorem pivotsig18_q (A : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) :
    pivotsig18B A x x = hermitemom18Q A x := by
  rw [pivotsig18_apply,show (1/2 : ℝ) * (Matrix.toBilin' A x x + Matrix.toBilin' A x x) =
    Matrix.toBilin' A x x by ring,Matrix.toBilin'_apply,hermitemom18Q]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
    rw [mul_comm (x i) (A i j)]

end Selection
