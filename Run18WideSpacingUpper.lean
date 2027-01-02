import Run18WideLogResult
import Run18RatePeakResult

/-! The same logarithmic correction for the maximizing shape transition in dimension at least four. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {ι : Type*} {F : Filter ι} {b : ι → ℝ} {u h x t y m s : ℝ}

variable {n : ℕ} {p : Fin (n+1) → ℝ} {j : Fin (n+1)}

variable {r g f : ι → ℝ} {N : ι → ℕ}

variable {a ε : ℝ} {l : ℕ}

theorem widespacing18_upper {c : ℕ} (hc : 1 < c) :
    Tendsto (fun u => (log (peakcut18H c u) - widelog18Base u (splitgain18Threshold c)) /
      ratescale18R u) (𝓝[>] 0) (𝓝 ratedil18K) := by
  exact widelog18_result (b:=fun u => u) (peakpin18_positive hc.le) tendsto_id
    (peakcut18_limit hc.le) (ratepeak18_relative hc)

end Selection
