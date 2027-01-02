import Run18RateLargeLimit
import Run18RateLargeSelect
import Run18RateLowerResult

/-! A one-sided bound in every ultrafilter below the given filter. No labels or convergence of maximizing tails need be chosen in the assumptions. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {ι : Type*} {F : Filter ι} {b : ι → ℝ} {u h x t y m s : ℝ}

variable {n : ℕ} {p : Fin (n+1) → ℝ} {j : Fin (n+1)}

variable {r g f : ι → ℝ} {N : ι → ℕ}

variable {a ε : ℝ} {l : ℕ}

theorem ratelarge18_result {c : ℕ} (hp : 0 < m) (hb : Tendsto b F (𝓝[>] 0))
    (hm : Tendsto (fun i => centerlaw18M (b i) (f i)) F (𝓝 m))
    (ht : ∀ᶠ i in F, peakpair18Win c (b i) (f i))
    (hf : limitpeak18Equal c m ∈ limitpeak18Maxima c m)
    (hl : m / ((c:ℝ)+1) < 1) (U : Ultrafilter ι) (hu : (U : Filter ι) ≤ F) :
    ∃ d : ι → ℝ, Tendsto d U (𝓝 0) ∧
      ∀ᶠ i in (U : Filter ι), d i ≤ ratecone18L (b i) (f i) m / ratescale18R (b i) := by
  obtain ⟨P,J,ho,ha⟩ := ratelarge18_choose ht
  let V i := ratecone18T (P i) (J i) (b i) m
  have hs := ratelower18_feasible hp hb hm ho
  have hh : shiftpair18Set (c+1) m ∈ Ultrafilter.map V U := Ultrafilter.mem_map.mpr (hu hs)
  obtain ⟨v,_,hv⟩ := (fill18_compact (c+1) m).ultrafilter_le_nhds' (Ultrafilter.map V U) hh
  rw [Ultrafilter.coe_map] at hv
  have hV : Tendsto V U (𝓝 v) := hv
  have hn := ratelarge18_limit hp (hb.mono_left hu) (hm.mono_left hu)
    (ho.filter_mono hu) (ha.filter_mono hu) hl hV
  exact ratelower18_result hp (hb.mono_left hu) (hm.mono_left hu)
    (ho.filter_mono hu) hf hV hn

end Selection
