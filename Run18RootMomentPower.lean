import Run18RootMomentRow
import Orbit11Threshold

/-! All signed moments and all indicator counts can be computed by the same integral, with distinct tied angles counted separately. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

variable {upper : Bool}

theorem rootmoment18_power (ha : 1 < α) (hs : Orbit11Strip upper n k l m h) (j : ℕ) :
    rootmoment18 k l m α h (fun w => (orbit11Signed upper w)^j) =
      ∑ u ∈ rootdirect18Row k l m α h, (orbit11Signed upper (orbit11Track k l m α h u))^j :=
  rootmoment18_row ha hs (fun w => (orbit11Signed upper w)^j)

theorem rootmoment18_test (ha : 1 < α) (hs : Orbit11Strip upper n k l m h)
    (P : ℝ → Prop) [DecidablePred P] :
    rootmoment18 k l m α h (fun w => if P w then 1 else 0) =
      (((rootdirect18Row k l m α h).filter (fun u => P (orbit11Track k l m α h u))).card : ℝ) := by
  rw [rootmoment18_row ha hs,← Finset.sum_filter]
  simp

end Selection
