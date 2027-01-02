import Run18TraceTransferWindow
import Run18TraceLawRange

/-! The deterministic secant window applies eventually, uniformly in the coalescence rate. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {ι : Type*} {F : Filter ι} {b : ι → ℝ} {u h x t y m s : ℝ}

variable {n : ℕ} {p : Fin (n+1) → ℝ} {j : Fin (n+1)}

variable {r g f : ι → ℝ} {N : ι → ℕ}

variable {a ε : ℝ} {l : ℕ}

theorem trtrans18_local (n : ℕ) [NeZero n] (hp : 0 < m) (hb : Tendsto b F (𝓝[>] 0))
    (hf : Tendsto f F (𝓝 m)) (hg : Tendsto g F (𝓝 m)) (hh : ∀ᶠ i in F, f i < g i) :
    ∀ᶠ i in F, Sec18Window (tailcurve18V n (b i)) (tailcurve18U n (b i))
      (trscale18R n (b i)) (trscale18B (m/2) (b i)) (f i) (g i) (trscale18J (b i)) := by
  have ha := hf.sub (trscale18_shift hb)
  have ht := hg.add (trscale18_shift hb)
  rw [sub_zero] at ha
  rw [add_zero] at ht
  have hx : 0 < m/2 := half_pos hp
  filter_upwards [(tendsto_nhdsWithin_iff.mp hb).2,
    (tendsto_nhdsWithin_iff.mp hb).1.eventually (gt_mem_nhds zero_lt_one),
    (centerlaw18_escape hb).eventually (eventually_gt_atTop 0),
    tailcurve18_range n hx (m+1) hb,hh,
    ha.eventually (lt_mem_nhds (half_lt_self hp)),
    ht.eventually (gt_mem_nhds (lt_add_one m))] with i hi hu hk hr hf' hl ht'
  exact trtrans18_window n hi (le_of_lt hu) hk hx hr hf' (le_of_lt hl) (le_of_lt ht')

end Selection
