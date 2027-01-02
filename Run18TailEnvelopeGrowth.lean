import Run18TailEnvelopeBand
import Run18TailEnvelopePoint

/-! Simultaneous bounds down to arbitrarily small positive tail mass. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {ι : Type*} {F : Filter ι} {b : ι → ℝ} {u h x t y : ℝ}


variable {r : ι → ℝ}

theorem tailenv18_growth (hb : Tendsto b F (𝓝[>] 0)) (hp : ∀ i, 0 ≤ r i)
    (hr : Tendsto (fun i => r i/centerlaw18K (b i)) F (𝓝 0)) :
    ∀ᶠ i in F, ∀ h ≥ -r i, |tailtay18T (b i) h| ≤ |h| + h^2 * ((horizon18Z+2)/2) := by
  filter_upwards [(tendsto_nhdsWithin_iff.mp hb).2,tailenv18_small hb hr,
    tailenv18_linear hb,tailenv18_global hb hp hr] with i hi hk ha hh
  exact fun _ h => tailenv18_point hi (hp i) hk ha hh h

theorem tailenv18_log (hb : Tendsto b F (𝓝[>] 0)) (hp : ∀ i, 0 ≤ r i)
    (hr : Tendsto (fun i => r i/centerlaw18K (b i)) F (𝓝 0)) :
    ∀ᶠ i in F, ∀ y ∈ Ioc (0:ℝ) (exp (r i)),
      |tailtay18T (b i) (-log y)| ≤ |log y| + (log y)^2 * ((horizon18Z+2)/2) := by
  filter_upwards [tailenv18_growth hb hp hr] with i hi
  intro y hy
  have ht := hi (-log y) (neg_le_neg ((log_le_iff_le_exp hy.1).mpr hy.2))
  rwa [abs_neg,neg_sq] at ht

end Selection
