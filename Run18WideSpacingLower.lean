import Run18WideLogResult
import Run18WideEventResult

/-! Expansion of the logarithm of each actual minimizing-support transition entropy. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {ι : Type*} {F : Filter ι} {b : ι → ℝ} {u h x t y m s : ℝ}

variable {n : ℕ} {p : Fin (n+1) → ℝ} {j : Fin (n+1)}

variable {r g f : ι → ℝ} {N : ι → ℕ}

variable {a ε : ℝ} {l : ℕ}

theorem widespacing18_lower (r : ℕ) :
    Tendsto (fun u => (log (rateuniversal18H r u) - widelog18Base u (rung18Next (r+1))) /
      ratescale18R u) (𝓝[>] 0) (𝓝 ratedil18K) := by
  have hp : 0 < rung18Next (r+1) := rung18_positive (Nat.succ_pos _) (Nat.succ_pos _)
  exact widelog18_result (b:=fun u => u) hp tendsto_id (tinyevent18_limit r)
    (rateuniversal18_relative r)

end Selection
