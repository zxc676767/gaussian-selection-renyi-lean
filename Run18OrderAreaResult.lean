import Run18OrderAreaLimit
import Run18OrderAreaZero

/-! Joint continuity for any two moving endpoints and a positive moving order increment. The integration domain may collapse. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

open MeasureTheory
variable {x y a b : ℝ} {i j : ℕ} {f : ℝ → ℝ}
variable {s t u' v : ℝ} {ι : Type*} {F : Filter ι} {B X Y : ι → ℝ}

variable [NeZero n]

theorem orderarea18_result {T : Type*} [TopologicalSpace T] [FirstCountableTopology T]
    {q : T} {g l r : T → ℝ} (hg : ContinuousAt g q) (hp : 0 < g q)
    (hl : ContinuousAt l q) (hr : ContinuousAt r q) (i : ℕ) :
    ContinuousAt (fun t => orderarea18I n i (g t) (l t) (r t)) q :=
  orderarea18_limit hp hg.tendsto hl.tendsto hr.tendsto i

end Selection
