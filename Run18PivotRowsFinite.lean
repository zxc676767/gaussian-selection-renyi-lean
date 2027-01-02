import Run18PivotSigResult
import Run18NewtonMomResult

/-! Only bounded pivot counts, the two polynomial constructions, and two finite vectors of moments occur in the decision function. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

open Polynomial
variable {ι : Type*} {S : Finset ι} {N : ℕ}

def pivotrows18Data (M N : ℕ) (μ ν : ℕ → ℝ) :=
  let P := newtonpoly18P M μ
  let Q := newtonpoly18P N ν
  hermitealg18Sum (hermitealg18Code P M Q N) fun p =>
    pivotsig18Sig (newtonmom18Mat N Q ν p)

def pivotrows18Finite {M N : ℕ} (v : Fin M → ℝ) (w : Fin N → ℝ) :=
  pivotrows18Data M N (newtonmom18Input v) (newtonmom18Input w)

theorem pivotrows18_data (M N : ℕ) (μ ν : ℕ → ℝ) :
    pivotrows18Data M N μ ν = newtonmom18Count M N μ ν := by
  simp only [pivotrows18Data,newtonmom18Count,hermitealg18Answer,pivotsig18_result]

open Classical in
theorem pivotrows18_finite {T : Finset ι} (hT : T ⊆ S) (a : ι → ℝ)
    (v : Fin S.card → ℝ) (w : Fin T.card → ℝ)
    (hv : ∀ j, v j = ∑ i ∈ S, (a i)^(j.val+1))
    (hw : ∀ j, w j = ∑ i ∈ T, (a i)^(j.val+1)) :
    pivotrows18Finite v w = ((T.filter fun i => ∀ k ∈ S, a k ≤ a i).card : ℝ) := by
  rw [pivotrows18Finite,pivotrows18_data]
  exact newtonmom18_result hT a v w hv hw

end Selection
