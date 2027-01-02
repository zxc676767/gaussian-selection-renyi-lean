import Orbit11Rows
import Orbit11Radius

/-! A two-level row carries just the chosen midpoint parameter if it has any normalized roots. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

theorem rootfin18_pair (k m : ℕ) (α h : ℝ) :
    {u : ℝ | Orbit11Root k 0 m α h u}.Finite := by
  apply (Set.finite_singleton (1/2:ℝ)).subset
  intro u hu
  change Orbit11Root k 0 m α h u at hu
  exact Set.mem_singleton_iff.mpr (hu.pair rfl)

end Selection
