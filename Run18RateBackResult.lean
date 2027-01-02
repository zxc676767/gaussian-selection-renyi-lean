import Run18RateBackRecover
import Run18RateBackFlat

/-! Along an arbitrary entropy path with positive limiting mass, the canonical equal-follower competitor is feasible, recovers exactly the constant vector, and dominates all feasible laws whenever a flat maximizer exists. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {ι : Type*} {F : Filter ι} {b : ι → ℝ} {u h x t y m s : ℝ}

variable {n : ℕ} {p : Fin (n+1) → ℝ} {j : Fin (n+1)}

variable {r g f : ι → ℝ} {N : ι → ℕ}

variable {a ε : ℝ} {l : ℕ}

theorem rateback18_result (c : ℕ) (hp : 0 < m) (hb : Tendsto b F (𝓝[>] 0))
    (hm : Tendsto (fun i => centerlaw18M (b i) (f i)) F (𝓝 m)) :
    ∀ᶠ i in F, Law (trcross18P (c+1) (b i) (f i)) ∧
      entropy (1+b i) (trcross18P (c+1) (b i) (f i)) = f i ∧
      (∀ k, trcross18P (c+1) (b i) (f i) k ≤ trcross18P (c+1) (b i) (f i) 0) ∧
      ratecone18T (trcross18P (c+1) (b i) (f i)) 0 (b i) m = limitpeak18Equal c m ∧
      (peakpin18Flat c (b i) (f i) → ∀ q : Fin (c+1+1) → ℝ, Law q →
        entropy (1+b i) q = f i → gaussianWidth q ≤
          gaussianWidth (trcross18P (c+1) (b i) (f i))) := by
  have hh := (tendsto_nhdsWithin_iff.mp hb).2.and (centerlaw18_domain hp hb hm)
  have hv := hh.mono fun i hi => rateback18_valid (c+1) hi.1 hi.2.2.1
  have hs : Tendsto (fun i => ratemass18S (trcross18P (c+1) (b i) (f i)) 0 (b i))
      F (𝓝 m) := tailmass18_limit (J:=fun _ => 0) hp hb hm hv
  filter_upwards [hv,hs.eventually (lt_mem_nhds hp),hh] with i hi hx hh'
  exact ⟨hi.1,hi.2.1,hi.2.2,rateback18_flat c hp hi.1 hx,fun hf _ hq he =>
    rateback18_best hh'.1 hh'.2.2.1 hf hq he⟩

end Selection
