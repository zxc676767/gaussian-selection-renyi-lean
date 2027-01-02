import Run18RootRankOrder
import Run18RootIntegralResult
import Orbit11Extract

/-! For a zero with exactly j predecessors, the set on which the integral initial count is at most j has length equal to that zero. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

variable {F : ℝ → ℝ} {x y : ℝ}

def rootrank18At (F : ℝ → ℝ) (j : ℕ) :=
  orbit11Length fun t => rootintegral18Count F 0 t ≤ j

theorem rootrank18_prefix (hc : ContinuousOn F (Ioo 0 1))
    (hf : (rootdepth18Set F 0 1).Finite) (hx : x ∈ Ioo (0:ℝ) 1) :
    rootintegral18Count F 0 x = (rootdepth18Set F 0 x).ncard :=
  (rootintegral18_result hc le_rfl hx.2.le hx.1 (hf.subset (rootrank18_mono F hx.2.le))).2.2

theorem rootrank18_at (hc : ContinuousOn F (Ioo 0 1))
    (hf : (rootdepth18Set F 0 1).Finite) (hx : x ∈ rootdepth18Set F 0 1) :
    rootrank18At F (rootdepth18Set F 0 x).ncard = x := by
  apply orbit11_cut_except hx.1
  · intro y hy hyx
    rw [rootrank18_prefix hc hf hy]
    exact Set.ncard_le_ncard (rootrank18_mono F hyx.le) (hf.subset (rootrank18_mono F hx.1.2.le))
  intro y hy hh
  rw [rootrank18_prefix hc hf hy] at hh
  exact le_of_not_gt fun h => (rootrank18_lt hf hx h hy.2.le).not_le hh

end Selection
