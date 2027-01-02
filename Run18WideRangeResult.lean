import Run18WideRangeTable
import Run18WideRangeSelect

/-! One monotone, divergent cutoff works for the exact support table, all its error bounds and both ambient-dimension statements at once. No explicit rate of divergence is claimed. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {ι : Type*} {F : Filter ι} {b : ι → ℝ} {u h x t y m s : ℝ}

variable {n : ℕ} {p : Fin (n+1) → ℝ} {j : Fin (n+1)}

variable {r g f : ι → ℝ} {N : ι → ℕ}

variable {a ε : ℝ} {l : ℕ}

def widerange18D := widerange18Cut widerange18Table

theorem widerange18_result :
    AntitoneOn widerange18D (Ioi 0) ∧ Tendsto widerange18D (𝓝[>] 0) atTop ∧
    ∀ᶠ u in 𝓝[>] (0:ℝ), widerange18Table (widerange18D u) u :=
  ⟨widerange18_mono _,widerange18_top widerange18_table,widerange18_spec widerange18_table⟩

end Selection
