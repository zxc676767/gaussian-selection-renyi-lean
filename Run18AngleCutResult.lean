import Run18AngleCutBase

/-! A single explicit cutoff works simultaneously in all finite dimensions, even at the entropy of the merged face. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

def anglecut18Uniform (α : ℝ) := anglefloor18Cut α (rankN (rankU (α-1)))

theorem anglecut18_row (ha : 1 < α) (hl : 0 < l) (R : Orbit11Root k l m α h u)
    (hh : h ≤ log ↑(k+l : ℕ)) {r : ℕ} (hr : k+l+m ≤ r) :
    anglefloor18Cut α r < u :=
  (anglecut18_anti ha hr).trans_lt (anglefloor18_result ha hl R hh)

theorem anglecut18_result (ha : 1 < α) :
    anglecut18Uniform α ∈ Ioo (0:ℝ) 1 ∧
    ∀ {k l m : ℕ} {h u : ℝ}, 0 < l → h ≤ log ↑(k+l : ℕ) →
      Orbit11Root k l m α h u → anglecut18Uniform α < u := by
  refine ⟨anglecut18_unit ha _,?_⟩
  intro k l m h u hl hh R
  exact anglecut18_row ha hl R hh (rootbox18_result ha hl R).2.1

end Selection
