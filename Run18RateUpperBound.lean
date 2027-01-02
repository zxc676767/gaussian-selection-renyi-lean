import Run18RateBackResult
import Run18RateCompareResult

/-! A flat maximizing law bounds the logarithmic shift from above by a vanishing term whenever a distinct co-winner exists in the limiting problem. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {ι : Type*} {F : Filter ι} {b : ι → ℝ} {u h x t y m s : ℝ}

variable {n : ℕ} {p : Fin (n+1) → ℝ} {j : Fin (n+1)}

variable {r g f : ι → ℝ} {N : ι → ℕ}

variable {a ε : ℝ} {l : ℕ}

variable {c : ℕ} {v : Fin (c+1) → ℝ}

theorem rateupper18_bound (hp : 0 < m) (hb : Tendsto b F (𝓝[>] 0))
    (hm : Tendsto (fun i => centerlaw18M (b i) (f i)) F (𝓝 m))
    (hf : ∀ᶠ i in F, peakpin18Flat c (b i) (f i))
    (hv : v ∈ limitpeak18Maxima c m) (hn : v ≠ limitpeak18Equal c m) :
    ∃ d : ι → ℝ, Tendsto d F (𝓝 0) ∧
      ∀ᶠ i in F, ratecone18L (b i) (f i) m / ratescale18R (b i) ≤ d i := by
  let P i := recovertail18Lift (1+b i) (f i) m v
  let Q i := trcross18P (c+1) (b i) (f i)
  have ha := recovertail18_exact hp hb hm hv.1
  have ht := rateback18_path hp hb hm hv.1
  have hq := rateback18_result c hp hb hm
  have hx : Tendsto (fun i => ratecone18T (P i) 0 (b i) m) F (𝓝 v) :=
    tendsto_const_nhds.congr' (ht.mono fun _ hi => hi.symm)
  have hy : Tendsto (fun i => ratecone18T (Q i) 0 (b i) m) F (𝓝 (limitpeak18Equal c m)) :=
    tendsto_const_nhds.congr' (hq.mono fun _ hi => hi.2.2.2.1.symm)
  have he := limitpeak18_equal c hp
  obtain ⟨d,hd,hs⟩ := ratecompare18_result (P:=P) (Q:=Q) (J:=fun _ => 0) (L:=fun _ => 0)
    hp hb hm ha (hq.mono fun _ hi => ⟨hi.1,hi.2.1,hi.2.2.1⟩) hv.1 he
    (show 0 < m/((c:ℝ)+1) by positivity) (fun _ => rfl) hn hx hy
  refine ⟨d,hd,?_⟩
  filter_upwards [ha,ht,hq,hs,hf] with i hi hk hq' hs' hf'
  apply hs'.2 (hq'.2.2.2.2 hf' _ hi.1 hi.2.1)
  dsimp only [P,Q]
  rw [hk,hq'.2.2.2.1]
  exact isMaxOn_iff.mp hv.2 _ he

end Selection
