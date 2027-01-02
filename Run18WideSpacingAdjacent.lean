import Run18WideSpacingDiff
import Run18WideSpacingLower

/-! An adjacent logarithmic spacing law in the original entropy variable. For fixed indices the error is little-oh of the common leading displacement. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {ι : Type*} {F : Filter ι} {b : ι → ℝ} {u h x t y m s : ℝ}

variable {n : ℕ} {p : Fin (n+1) → ℝ} {j : Fin (n+1)}

variable {r g f : ι → ℝ} {N : ι → ℕ}

variable {a ε : ℝ} {l : ℕ}

theorem widespacing18_step (r : ℕ) :
    log (rung18Next (r+2) / rung18Next (r+1)) =
      log (((r+3:ℕ):ℝ) / ((r+1:ℕ):ℝ)) / 2 := by
  have hp : 0 < rung18Next (r+1) := rung18_positive (Nat.succ_pos _) (Nat.succ_pos _)
  have hq : 0 < rung18Next (r+2) := rung18_positive (Nat.succ_pos _) (Nat.succ_pos _)
  rw [log_div hq.ne' hp.ne',rung18Next,rung18Next,
    rung18_log (Nat.succ_pos _) (Nat.succ_pos _),rung18_log (Nat.succ_pos _) (Nat.succ_pos _),
    log_div (by positivity) (by positivity)]
  ring

theorem widespacing18_adjacent (r : ℕ) :
    Tendsto (fun u => (log (rateuniversal18H (r+1) u / rateuniversal18H r u) -
      log (((r+3:ℕ):ℝ) / ((r+1:ℕ):ℝ)) / 2)/ratescale18R u) (𝓝[>] 0) (𝓝 0) := by
  have hp : 0 < rung18Next (r+1) := rung18_positive (Nat.succ_pos _) (Nat.succ_pos _)
  have hq : 0 < rung18Next (r+2) := rung18_positive (Nat.succ_pos _) (Nat.succ_pos _)
  simp_rw [← widespacing18_step]
  exact widespacing18_diff hq hp ((wideevent18_result (r+1)).mono fun _ hi => hi.1.1)
    ((wideevent18_result r).mono fun _ hi => hi.1.1)
    (widespacing18_lower (r+1)) (widespacing18_lower r)

end Selection
