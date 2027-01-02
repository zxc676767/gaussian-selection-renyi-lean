import Run18WideSpacingDiff
import Run18WideSpacingLower
import Run18WideSpacingUpper

/-! Cancellation between an upper shape transition and any fixed lower support transition, in the original entropy variable. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {ι : Type*} {F : Filter ι} {b : ι → ℝ} {u h x t y m s : ℝ}

variable {n : ℕ} {p : Fin (n+1) → ℝ} {j : Fin (n+1)}

variable {r g f : ι → ℝ} {N : ι → ℕ}

variable {a ε : ℝ} {l : ℕ}

theorem widespacing18_mixed {c : ℕ} (hc : 1 < c) (r : ℕ) :
    Tendsto (fun u => (log (peakcut18H c u / rateuniversal18H r u) -
      log (splitgain18Threshold c / rung18Next (r+1)))/ratescale18R u)
      (𝓝[>] 0) (𝓝 0) := by
  have hp : 0 < rung18Next (r+1) := rung18_positive (Nat.succ_pos _) (Nat.succ_pos _)
  have hq := peakpin18_positive hc.le
  have hb : Tendsto (fun u : ℝ => u) (𝓝[>] 0) (𝓝[>] 0) := tendsto_id
  have hh := centerlaw18_domain hq hb (peakcut18_limit hc.le)
  exact widespacing18_diff hq hp (hh.mono fun _ hi => hi.2.1.1)
    ((wideevent18_result r).mono fun _ hi => hi.1.1) (widespacing18_upper hc)
    (widespacing18_lower r)

end Selection
