import Run18TraceTransferLocal
import Run18TraceTransferGap
import Run18TraceScaleResult
import Run18SecantResult

/-! Asymptotic slope of the exact centered Gaussian width per follower at every positive rescaled mass. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {ι : Type*} {F : Filter ι} {b : ι → ℝ} {u h x t y m s : ℝ}

variable {n : ℕ} {p : Fin (n+1) → ℝ} {j : Fin (n+1)}

variable {r g f : ι → ℝ} {N : ι → ℕ}

variable {a ε : ℝ} {l : ℕ}

theorem trtrans18_result (n : ℕ) [NeZero n] (hp : 0 < m) (hb : Tendsto b F (𝓝[>] 0))
    (hf : Tendsto f F (𝓝 m)) (hg : Tendsto g F (𝓝 m)) (hh : ∀ᶠ i in F, f i < g i) :
    Tendsto (fun i => sec18S (tailcurve18V n (b i)) (f i) (g i))
      F (𝓝 ((log m)^2 * tailtay18C)) :=
  sec18_transfer hf hg (trscale18_shift hb) (trscale18_product hb (m/2))
    (trtrans18_local n hp hb hf hg hh)
    (fun _ hv => trscale18_result n hp hb hv) (fun _ hv => trtrans18_gap n hp hb hv)

end Selection
