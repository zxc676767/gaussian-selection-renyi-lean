import Run18RateLowerShape

/-! A maximizing path with a nonconstant limiting tail yields the opposite displacement inequality when the constant vector maximizes the limiting cost. -/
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

theorem ratelower18_result [F.NeBot] (hp : 0 < m) (hb : Tendsto b F (𝓝[>] 0))
    (hm : Tendsto (fun i => centerlaw18M (b i) (f i)) F (𝓝 m))
    (ho : ∀ᶠ i in F, Orbit11Opt true (1+b i) (f i) (P i) ∧
      ∀ k, P i k ≤ P i (J i))
    (hf : limitpeak18Equal c m ∈ limitpeak18Maxima c m)
    (hV : Tendsto (fun i => ratecone18T (P i) (J i) (b i) m) F (𝓝 v))
    (hn : v ≠ limitpeak18Equal c m) :
    ∃ d : ι → ℝ, Tendsto d F (𝓝 0) ∧
      ∀ᶠ i in F, d i ≤ ratecone18L (b i) (f i) m / ratescale18R (b i) := by
  let Q i := trcross18P (c+1) (b i) (f i)
  have hq := rateback18_result c hp hb hm
  have hy : Tendsto (fun i => ratecone18T (Q i) 0 (b i) m) F (𝓝 (limitpeak18Equal c m)) :=
    tendsto_const_nhds.congr' (hq.mono fun _ hi => hi.2.2.2.1.symm)
  have hv := ratelower18_limit hp hb hm ho hV
  obtain ⟨d,hd,hs⟩ := ratecompare18_result (P:=P) (Q:=Q) (J:=J) (L:=fun _ => 0)
    hp hb hm (ho.mono fun _ hi => ⟨hi.1.1,hi.1.2.1,hi.2⟩)
    (hq.mono fun _ hi => ⟨hi.1,hi.2.1,hi.2.2.1⟩) hv hf.1
    (show 0 < m/((c:ℝ)+1) by positivity) (fun _ => rfl) hn hV hy
  refine ⟨d,hd,?_⟩
  filter_upwards [ho,hq,hs,ratelower18_feasible hp hb hm ho] with i hi hq' hs' ht
  have hmax : IsMaxOn gaussianWidth {r | Law r ∧ entropy (1+b i) r = f i} (P i) :=
    hi.1.2.2
  apply hs'.1 (isMaxOn_iff.mp hmax (Q i) ⟨hq'.1,hq'.2.1⟩)
  dsimp only [Q]
  rw [hq'.2.2.2.1]
  exact isMaxOn_iff.mp hf.2 _ ht

end Selection
