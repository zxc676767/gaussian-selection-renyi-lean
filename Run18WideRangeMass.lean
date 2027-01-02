import Run18WideLogResult
import Run18WideEventResult

/-! Logarithmic displacement on the mass scale at the fixed adjacent tie. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {ι : Type*} {F : Filter ι} {b : ι → ℝ} {u h x t y m s : ℝ}

variable {n : ℕ} {p : Fin (n+1) → ℝ} {j : Fin (n+1)}

variable {r g f : ι → ℝ} {N : ι → ℕ}

variable {a ε : ℝ} {l : ℕ}

def widerange18M (r : ℕ) (u : ℝ) := centerlaw18M u (rateuniversal18H r u)

theorem widerange18_mass (r : ℕ) :
    Tendsto (fun u => (log (widerange18M r u) - log (rung18Next (r+1))) /
      ratescale18R u) (𝓝[>] 0) (𝓝 ratedil18K) := by
  have hp : 0 < rung18Next (r+1) := rung18_positive (Nat.succ_pos _) (Nat.succ_pos _)
  exact widelog18_mass hp (tinyevent18_limit r) (rateuniversal18_relative r)

theorem widerange18_pos (r : ℕ) :
    ∀ᶠ u in 𝓝[>] (0:ℝ), 0 < widerange18M r u := by
  have hp : 0 < rung18Next (r+1) := rung18_positive (Nat.succ_pos _) (Nat.succ_pos _)
  exact (tinyevent18_limit r).eventually (lt_mem_nhds hp)

end Selection
