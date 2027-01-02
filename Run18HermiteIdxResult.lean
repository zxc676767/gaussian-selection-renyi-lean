import Run18HermiteIdxLower
import Run18HermiteIdxUpper
import Run18HermiteIdxNeg

/-! Hermite signature for a finite list of real nodes. The weight can be any real function and the order of the matrix can be as low as the number of distinct nodes. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

open Polynomial
variable {ι : Type*} {S : Finset ι} {f g : ℝ → ℝ} {N : ℕ} {D : Finset ℝ}

theorem hermiteidx18_greatest (S : Finset ι) (a : ι → ℝ) (g : ℝ → ℝ)
    (hN : (S.image a).card ≤ N) :
    IsGreatest (hermiteidx18Dims (hermitemom18Mat S a g N))
      (hermiteidx18Set (S.image a) g).card :=
  ⟨hermiteidx18_lower S a g hN,fun _ hr => hermiteidx18_upper S a g hr⟩

theorem hermiteidx18_pos (S : Finset ι) (a : ι → ℝ) (g : ℝ → ℝ)
    (hN : (S.image a).card ≤ N) :
    hermiteidx18Pos (hermitemom18Mat S a g N) = (hermiteidx18Set (S.image a) g).card :=
  (hermiteidx18_greatest S a g hN).csSup_eq

theorem hermiteidx18_result (S : Finset ι) (a : ι → ℝ) (g : ℝ → ℝ)
    (hN : (S.image a).card ≤ N) :
    hermiteidx18Sig (hermitemom18Mat S a g N) = ∑ x ∈ S.image a, Real.sign (g x) := by
  rw [hermiteidx18Sig,hermiteidx18_neg,hermiteidx18_pos S a g hN,
    hermiteidx18_pos S a _ hN,hermiteidx18_sign]

end Selection
