import Run18SignRowsSigned
import Run18SignTiesResult

/-! The exact number of winning indices in any multiplicity row, including an empty row. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

variable {upper : Bool}

def signrows18Count (upper : Bool) (n k l m : ℕ) (α h : ℝ) :=
  signties18Sum (rootfull18Index upper n α h) (rootfull18Row upper n k l m α h)
    (signrows18Score upper α h)

open Classical in
theorem signrows18_count (upper : Bool) (n k l m : ℕ) (α h : ℝ) :
    signrows18Count upper n k l m α h =
      (((rootfull18Row upper n k l m α h).filter fun I =>
        I ∈ rootfull18Win upper n α h).card : ℝ) := by
  classical
  have hsub := signrows18_sub upper n k l m α h
  rw [signrows18Count,signties18_result hsub]
  apply congrArg (fun s : Finset (Orbit11Index n) => (s.card : ℝ))
  exact Finset.filter_congr fun I hi => signrows18_signed I (hsub hi)

end Selection
