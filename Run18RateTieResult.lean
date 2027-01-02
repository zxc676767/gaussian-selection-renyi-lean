import Run18RateTieLog
import Run18RateTieTransfer

/-! All pairwise crossing paths confined to any compact subset of positive masses have an identical relative first order shift. No limiting mass is supplied. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {ι : Type*} {F : Filter ι} {b : ι → ℝ} {u h x t y m s : ℝ}

variable {n : ℕ} {p : Fin (n+1) → ℝ} {j : Fin (n+1)}

variable {r g f : ι → ℝ} {N : ι → ℕ}

variable {a ε : ℝ} {l : ℕ}

theorem ratetie18_path [F.NeBot] (hn : 0 < n) (hl : n < l) (hp : 0 < m)
    (hb : Tendsto b F (𝓝[>] 0))
    (hf : Tendsto (fun i => centerlaw18M (b i) (f i)) F (𝓝 m))
    (ht : ∀ᶠ i in F, tailbr18W n (1+b i) (f i) = tailbr18W l (1+b i) (f i)) :
    Tendsto (fun i => (centerlaw18M (b i) (f i)-rung18Cut n l) / ratescale18R (b i))
      F (𝓝 (ratedil18K*rung18Cut n l)) := by
  have hz := trcross18_locate hn hl hp hb hf
  have he : m = rung18Cut n l :=
    le_antisymm (hz.2 (ht.mono fun _ hi => (ratetie18_gap hi).le))
      (hz.1 (ht.mono fun _ hi => (ratetie18_gap hi).ge))
  subst m
  exact ratetie18_exp hp hb hf (ratetie18_log hn hl hp hb hf ht)

theorem ratetie18_result {K : Set ℝ} (hn : 0 < n) (hl : n < l)
    (hc : IsCompact K) (hk : ∀ x ∈ K, 0 < x) (hb : Tendsto b F (𝓝[>] 0))
    (hm : ∀ᶠ i in F, centerlaw18M (b i) (f i) ∈ K)
    (ht : ∀ᶠ i in F, tailbr18W n (1+b i) (f i) = tailbr18W l (1+b i) (f i)) :
    Tendsto (fun i => (centerlaw18M (b i) (f i)-rung18Cut n l) / ratescale18R (b i))
      F (𝓝 (ratedil18K*rung18Cut n l)) := by
  apply (tendsto_iff_ultrafilter _ _ _).mpr
  intro U hu
  let M i := centerlaw18M (b i) (f i)
  have ha : K ∈ Ultrafilter.map M U := Ultrafilter.mem_map.mpr (hu hm)
  obtain ⟨x,hx,hy⟩ := hc.ultrafilter_le_nhds' (Ultrafilter.map M U) ha
  rw [Ultrafilter.coe_map] at hy
  have hf : Tendsto M U (𝓝 x) := hy
  exact ratetie18_path hn hl (hk x hx) (hb.mono_left hu) hf (ht.filter_mono hu)

end Selection
