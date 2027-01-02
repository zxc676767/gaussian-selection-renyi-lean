import Run18RootMomentPower
import Run18RootMomentOpt

/-! A single indicator trace gives the number of globally winning angles in any admissible multiplicity row. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

variable {upper : Bool}

def rootmoment18Wins (upper : Bool) (n k l m : ℕ) (α h : ℝ) :=
  rootmoment18 k l m α h (fun w => if w = orbit11Answer upper n α h then 1 else 0)

open Classical in
def rootmoment18Angles [NeZero n] (α : ℝ) (hs : Orbit11Strip upper n k l m h) :=
  (rootdirect18Row k l m α h).filter (fun u =>
    Orbit11Opt upper α h (orbit11Point α h u hs.1))

theorem rootmoment18_result [NeZero n] (ha : 1 < α) (hs : Orbit11Strip upper n k l m h) :
    rootmoment18Wins upper n k l m α h = ((rootmoment18Angles α hs).card : ℝ) := by
  classical
  rw [rootmoment18Wins,rootmoment18_test ha hs (fun w => w = orbit11Answer upper n α h)]
  apply congrArg (fun S : Finset ℝ => (S.card : ℝ))
  exact Finset.filter_congr fun _ hu => rootmoment18_opt ha hs hu

end Selection
