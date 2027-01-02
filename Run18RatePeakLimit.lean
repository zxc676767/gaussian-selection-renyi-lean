import Run18RatePeakLog
import Run18RateTieTransfer
import Run18PeakRightWinner
import Run18PeakBoundaryResult

/-! First order shift of the unique upper shape threshold for every fixed dimension at least four. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {ι : Type*} {F : Filter ι} {b : ι → ℝ} {u h x t y m s : ℝ}

variable {n : ℕ} {p : Fin (n+1) → ℝ} {j : Fin (n+1)}

variable {r g f : ι → ℝ} {N : ι → ℕ}

variable {a ε : ℝ} {l : ℕ}

variable {c : ℕ}

theorem ratepeak18_limit (hc : 1 < c) :
    Tendsto (fun u => (centerlaw18M u (peakcut18H c u) - splitgain18Threshold c) /
      ratescale18R u) (𝓝[>] 0) (𝓝 (ratedil18K * splitgain18Threshold c)) := by
  have hb : Tendsto (fun u : ℝ => u) (𝓝[>] 0) (𝓝[>] 0) := tendsto_id
  have hm := peakcut18_limit hc.le
  have hf : ∀ᶠ u : ℝ in 𝓝[>] 0, peakpin18Flat c u (peakcut18H c u) := by
    filter_upwards [self_mem_nhdsWithin,(peakcut18_result hc).2] with u hu he
    exact peakbd18_result hc.le hu ((he _).mpr rfl)
  have hs := ratepeak18_log hc hb hm hf (peakright18_win hc)
  exact ratetie18_exp (peakpin18_positive hc.le) hb hm hs

end Selection
