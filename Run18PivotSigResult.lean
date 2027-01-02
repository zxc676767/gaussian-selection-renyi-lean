import Run18PivotSigIndex
import Run18PivotCertResult

/-! The signed difference of two bounded positive-pivot counts equals the signature used for moment matrices. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

def pivotsig18Pos (A : Matrix (Fin n) (Fin n) ℝ) :=
  pivotcert18Run n (pivotsig18B A)

def pivotsig18Sig (A : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  (pivotsig18Pos A : ℝ) - (pivotsig18Pos (-A) : ℝ)

theorem pivotsig18_pos (A : Matrix (Fin n) (Fin n) ℝ) :
    pivotsig18Pos A = hermiteidx18Pos A :=
  (pivotsig18_index A (pivotcert18_result (pivotsig18_sym A))).symm

theorem pivotsig18_result (A : Matrix (Fin n) (Fin n) ℝ) :
    pivotsig18Sig A = hermiteidx18Sig A := by
  rw [pivotsig18Sig,pivotsig18_pos,pivotsig18_pos,hermiteidx18Sig]

end Selection
