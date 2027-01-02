import Run18TraceChargeLimit
import Run18TraceChargeOrder
import Run18SecantSmooth

/-! Positive limiting slope of the normalized entropy charge along any pair of coalescing paths. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {ι : Type*} {F : Filter ι} {b : ι → ℝ} {u h x t y m s : ℝ}

variable {n : ℕ} {p : Fin (n+1) → ℝ} {j : Fin (n+1)}

variable {r g f : ι → ℝ} {N : ι → ℕ}

variable {a ε : ℝ} {l : ℕ}

theorem tracech18_result (n : ℕ) [NeZero n] (hp : 0 < m) (hb : Tendsto b F (𝓝[>] 0))
    (hf : Tendsto f F (𝓝 m)) (hg : Tendsto g F (𝓝 m)) (hh : ∀ᶠ i in F, f i < g i) :
    Tendsto (fun i => sec18S (tailcurve18C n (b i)) (f i) (g i)) F (𝓝 centerlaw18L) := by
  refine sec18_smooth (R:=fun i => tracech18G n (b i)) hf hg hh ?_
    (fun _ hv => tracech18_limit n hp hb hv)
  filter_upwards [tailcurve18_path n hp hb hf,tailcurve18_path n hp hb hg,
    (tendsto_nhdsWithin_iff.mp hb).2] with i hx hy hi
  exact fun _ ht => tracech18_d hi (tracech18_segment hx hy ht)

end Selection
