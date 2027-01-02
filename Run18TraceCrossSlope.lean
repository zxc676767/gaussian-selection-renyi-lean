import Run18TraceCrossAlgebra
import Run18TraceChartResult

/-! At the candidate tie the difference of the exact normalized secants has a strictly positive limit. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {ι : Type*} {F : Filter ι} {b : ι → ℝ} {u h x t y m s : ℝ}

variable {n : ℕ} {p : Fin (n+1) → ℝ} {j : Fin (n+1)}

variable {r g f : ι → ℝ} {N : ι → ℕ}

variable {a ε : ℝ} {l : ℕ}

theorem trcross18_slope (n l : ℕ) [NeZero n] [NeZero l]
    (hb : Tendsto b F (𝓝[>] 0))
    (hf : Tendsto (fun i => centerlaw18M (b i) (f i)) F (𝓝 (rung18Cut n l)))
    (hg : Tendsto (fun i => centerlaw18M (b i) (g i)) F (𝓝 (rung18Cut n l)))
    (hh : ∀ᶠ i in F, f i < g i) :
    Tendsto (fun i => trchart18S n (b i) (f i) (g i) -
      trchart18S l (b i) (f i) (g i)) F (𝓝 (trcross18A n l)) := by
  have hp := rung18_positive (NeZero.pos n) (NeZero.pos l)
  rw [←trcross18_at (NeZero.pos _) (NeZero.pos _)]
  exact (trchart18_result n hp hb hf hg hh).sub (trchart18_result l hp hb hf hg hh)

end Selection
