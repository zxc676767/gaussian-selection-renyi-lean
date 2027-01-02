import Run18RateBackResult
import Run18RateCompareResult

/-! The moving and limiting tails of the chosen maximizers belong to the same fixed simplex. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {ι : Type*} {F : Filter ι} {b : ι → ℝ} {u h x t y m s : ℝ}

variable {n : ℕ} {p : Fin (n+1) → ℝ} {j : Fin (n+1)}

variable {r g f : ι → ℝ} {N : ι → ℕ}

variable {a ε : ℝ} {l : ℕ}

variable {c : ℕ} {v : Fin (c+1) → ℝ}
variable {P : ι → Fin (c+1+1) → ℝ} {J : ι → Fin (c+1+1)}

theorem ratelower18_feasible (hp : 0 < m) (hb : Tendsto b F (𝓝[>] 0))
    (hm : Tendsto (fun i => centerlaw18M (b i) (f i)) F (𝓝 m))
    (ho : ∀ᶠ i in F, Orbit11Opt true (1+b i) (f i) (P i) ∧
      ∀ k, P i k ≤ P i (J i)) :
    ∀ᶠ i in F, ratecone18T (P i) (J i) (b i) m ∈ shiftpair18Set (c+1) m := by
  have hs : Tendsto (fun i => ratemass18S (P i) (J i) (b i)) F (𝓝 m) :=
    tailmass18_limit hp hb hm (ho.mono fun _ hi => ⟨hi.1.1,hi.1.2.1,hi.2⟩)
  filter_upwards [ho,hs.eventually (lt_mem_nhds hp)] with i hi hh
  exact ratecone18_set hp hi.1.1 hh

theorem ratelower18_limit [F.NeBot] (hp : 0 < m) (hb : Tendsto b F (𝓝[>] 0))
    (hm : Tendsto (fun i => centerlaw18M (b i) (f i)) F (𝓝 m))
    (ho : ∀ᶠ i in F, Orbit11Opt true (1+b i) (f i) (P i) ∧
      ∀ k, P i k ≤ P i (J i))
    (hV : Tendsto (fun i => ratecone18T (P i) (J i) (b i) m) F (𝓝 v)) :
    v ∈ shiftpair18Set (c+1) m := by
  have hs := ratelower18_feasible hp hb hm ho
  exact tailmass18_cluster (hs.mono fun _ hi => hi.1)
    (tendsto_const_nhds.congr' (hs.mono fun _ hi => hi.2.symm)) hV

end Selection
