import Run18TraceCrossExclude
import Run18TailRegionUniform

/-! A uniform two-point test on arbitrary compact sets, without requiring connectedness. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {ι : Type*} {F : Filter ι} {b : ι → ℝ} {u h x t y m s : ℝ}

variable {n : ℕ} {p : Fin (n+1) → ℝ} {j : Fin (n+1)}

variable {r g f : ι → ℝ} {N : ι → ℕ}

variable {a ε : ℝ} {l : ℕ}

theorem trcross18_uniform (hn : 0 < n) (hl : n < l)
    {K : Set ℝ} (hK : IsCompact K) (hk : ∀ m ∈ K, 0 < m) :
    ∀ᶠ u : ℝ in 𝓝[>] 0, ∀ x y, centerlaw18M u x ∈ K → centerlaw18M u y ∈ K →
      x < y → 0 ≤ trcross18Gap n l u x → 0 < trcross18Gap n l u y := by
  let B (u : ℝ) (w : ℝ × ℝ) := centerlaw18M u w.1 ∈ K ∧ centerlaw18M u w.2 ∈ K ∧
    w.1 < w.2 ∧ 0 ≤ trcross18Gap n l u w.1 ∧ trcross18Gap n l u w.2 ≤ 0
  have he : ∀ᶠ u : ℝ in 𝓝[>] 0, ∀ w, B u w → False := by
    apply tailflat18_filter
    intro G _ hG z hz
    let U := Ultrafilter.of G
    have hu : (U : Filter ℝ) ≤ G := Ultrafilter.of_le G
    have ht := hz.filter_mono hu
    have hx : K ∈ U.map (fun u => centerlaw18M u (z u).1) := ht.mono fun _ h => h.1
    have hy : K ∈ U.map (fun u => centerlaw18M u (z u).2) := ht.mono fun _ h => h.2.1
    obtain ⟨x,hx',hf⟩ := hK.ultrafilter_le_nhds' _ hx
    obtain ⟨y,hy',hg⟩ := hK.ultrafilter_le_nhds' _ hy
    have hb : Tendsto (fun u : ℝ => u) (U : Filter ℝ) (𝓝[>] 0) := tendsto_id.mono_left (hu.trans hG)
    exact trcross18_exclude (f:=fun u => (z u).1) (g:=fun u => (z u).2)
      hn hl (hk x hx') (hk y hy') hb hf hg (ht.mono fun _ h => h.2.2.1)
      (ht.mono fun _ h => h.2.2.2.1) (ht.mono fun _ h => h.2.2.2.2)
  filter_upwards [he] with u hi
  exact fun x y hx hy ht h => lt_of_not_ge fun hs => hi (x,y) ⟨hx,hy,ht,h,hs⟩

end Selection
