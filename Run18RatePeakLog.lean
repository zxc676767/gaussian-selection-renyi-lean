import Run18RateLargeResult
import Run18RateUpperResult

/-! At coexistence the corrected logarithmic mass displacement is smaller than the first correction scale. Compactness is applied to individual ultrafilters, so the maximizing laws may vary arbitrarily. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {ι : Type*} {F : Filter ι} {b : ι → ℝ} {u h x t y m s : ℝ}

variable {n : ℕ} {p : Fin (n+1) → ℝ} {j : Fin (n+1)}

variable {r g f : ι → ℝ} {N : ι → ℕ}

variable {a ε : ℝ} {l : ℕ}

variable {c : ℕ}

theorem ratepeak18_log (hc : 1 < c) (hb : Tendsto b F (𝓝[>] 0))
    (hm : Tendsto (fun i => centerlaw18M (b i) (f i)) F (𝓝 (splitgain18Threshold c)))
    (hf : ∀ᶠ i in F, peakpin18Flat c (b i) (f i))
    (ht : ∀ᶠ i in F, peakpair18Win c (b i) (f i)) :
    Tendsto (fun i => ratecone18L (b i) (f i) (splitgain18Threshold c) /
      ratescale18R (b i)) F (𝓝 0) := by
  have hp := peakpin18_positive hc.le
  have hw := limitpeak18_small hc.le hp le_rfl
  obtain ⟨d,hd,hu⟩ := rateupper18_result hc hb hm hf
  apply (tendsto_iff_ultrafilter _ _ _).mpr
  intro U hU
  obtain ⟨g,hg,hl⟩ := ratelarge18_result hp hb hm ht hw (rateupper18_small hc) U hU
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hg (hd.mono_left hU) hl (hu.filter_mono hU)

end Selection
