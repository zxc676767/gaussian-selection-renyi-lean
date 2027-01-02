import Run18RootLowLeft
import Run18RootArcResult

/-! All stationary roots in the low-entropy region form a finite set, including the equality boundary. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

theorem rootlow18_result (ha : 1 < α) (hl : 0 < l) (hh : h ≤ log ↑(k+l : ℕ)) :
    {u : ℝ | Orbit11Root k l m α h u}.Finite := by
  by_contra hi
  change {u : ℝ | Orbit11Root k l m α h u}.Infinite at hi
  obtain ⟨s,hs⟩ := hi.nonempty
  change Orbit11Root k l m α h s at hs
  obtain ⟨d,hd⟩ := (rootarc18_result ha hl hi 0 ⟨le_rfl,zero_le_one⟩).self_of_nhds
  exact (not_lt_of_ge hh) (rootlow18_left ha hs.shape.left hs.shape.right hd.1 hd.2.1)

end Selection
