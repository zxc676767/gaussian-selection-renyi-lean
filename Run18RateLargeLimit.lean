import Run18RateLargeTwo
import Run18RateLowerShape

/-! Every limiting normalized tail of such maximizers differs from the flat vector whenever the latter lies strictly below one. -/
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

theorem ratelarge18_limit [F.NeBot] (hp : 0 < m) (hb : Tendsto b F (𝓝[>] 0))
    (hm : Tendsto (fun i => centerlaw18M (b i) (f i)) F (𝓝 m))
    (ho : ∀ᶠ i in F, Orbit11Opt true (1+b i) (f i) (P i) ∧
      ∀ k, P i k ≤ P i (J i))
    (ht : ∀ᶠ i in F, peakpair18Two (P i) (b i))
    (hl : m / ((c:ℝ)+1) < 1)
    (hV : Tendsto (fun i => ratecone18T (P i) (J i) (b i) m) F (𝓝 v)) :
    v ≠ limitpeak18Equal c m := by
  intro he
  subst v
  obtain ⟨z,hz,hz'⟩ := exists_between hl
  have hs : Tendsto (fun i => ratemass18S (P i) (J i) (b i)) F (𝓝 m) :=
    tailmass18_limit hp hb hm (ho.mono fun _ hi => ⟨hi.1.1,hi.1.2.1,hi.2⟩)
  have hm' : Tendsto (fun i => m / ratemass18S (P i) (J i) (b i)) F (𝓝 1) := by
    have hc : Tendsto (fun _ : ι => m) F (𝓝 m) := tendsto_const_nhds
    simpa only [div_self hp.ne'] using hc.div hs hp.ne'
  have hx : ∀ᶠ i in F, ∀ k, ratecone18T (P i) (J i) (b i) m k < z :=
    eventually_all.mpr fun k => (tendsto_pi_nhds.mp hV k).eventually (gt_mem_nhds hz)
  obtain ⟨i,hi,ha,hb',hc⟩ := (ht.and ((hs.eventually (lt_mem_nhds hp)).and
    ((hm'.eventually (lt_mem_nhds hz')).and hx))).exists
  obtain ⟨k,hk⟩ := ratelarge18_two (J i) hp ha hi
  exact (not_lt_of_ge (le_trans (le_of_lt hb') hk)) (hc k)

end Selection
