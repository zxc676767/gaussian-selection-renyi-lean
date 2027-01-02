import Run18RateUpperPartner
import Run18RateUpperBound

/-! Necessary one-sided displacement bound along every path with a flat optimizer at the nondegenerate transition scale. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {ι : Type*} {F : Filter ι} {b : ι → ℝ} {u h x t y m s : ℝ}

variable {n : ℕ} {p : Fin (n+1) → ℝ} {j : Fin (n+1)}

variable {r g f : ι → ℝ} {N : ι → ℕ}

variable {a ε : ℝ} {l : ℕ}

theorem rateupper18_result {c : ℕ} (hc : 1 < c) (hb : Tendsto b F (𝓝[>] 0))
    (hm : Tendsto (fun i => centerlaw18M (b i) (f i)) F (𝓝 (splitgain18Threshold c)))
    (hf : ∀ᶠ i in F, peakpin18Flat c (b i) (f i)) :
    ∃ d : ι → ℝ, Tendsto d F (𝓝 0) ∧
      ∀ᶠ i in F, ratecone18L (b i) (f i) (splitgain18Threshold c) / ratescale18R (b i) ≤ d i := by
  obtain ⟨v,hv,hn⟩ := rateupper18_partner hc
  exact rateupper18_bound (peakpin18_positive hc.le) hb hm hf hv hn

end Selection
