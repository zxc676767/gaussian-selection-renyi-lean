import Run18TraceScaleShift
import Run18TraceScaleError
import Run18TailTaylorResult

/-! Convergence of the smooth slope, with the exact entropy correction included. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {ι : Type*} {F : Filter ι} {b : ι → ℝ} {u h x t y m s : ℝ}

variable {n : ℕ} {p : Fin (n+1) → ℝ} {j : Fin (n+1)}

variable {r g f : ι → ℝ} {N : ι → ℕ}

variable {a ε : ℝ} {l : ℕ}

theorem trscale18_result (n : ℕ) (hp : 0 < m) (hb : Tendsto b F (𝓝[>] 0))
    (hg : Tendsto g F (𝓝 m)) :
    Tendsto (fun i => trscale18R n (b i) (g i)) F (𝓝 ((log m)^2 * tailtay18C)) := by
  simpa only [add_zero] using (tailtay18_log hb hg hp).add (trscale18_error n hp hb hg)

end Selection
