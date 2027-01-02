import Run18TraceCrossStrict
import Run18TraceCrossLimits

/-! Exclude two ordered entropy paths giving a reversed comparison, including two exact equalities. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {ι : Type*} {F : Filter ι} {b : ι → ℝ} {u h x t y m s : ℝ}

variable {n : ℕ} {p : Fin (n+1) → ℝ} {j : Fin (n+1)}

variable {r g f : ι → ℝ} {N : ι → ℕ}

variable {a ε : ℝ} {l : ℕ}

theorem trcross18_exclude [F.NeBot] (hn : 0 < n) (hl : n < l)
    (hx : 0 < x) (hy : 0 < y) (hb : Tendsto b F (𝓝[>] 0))
    (hf : Tendsto (fun i => centerlaw18M (b i) (f i)) F (𝓝 x))
    (hg : Tendsto (fun i => centerlaw18M (b i) (g i)) F (𝓝 y))
    (hh : ∀ᶠ i in F, f i < g i)
    (hs : ∀ᶠ i in F, 0 ≤ trcross18Gap n l (b i) (f i))
    (ht : ∀ᶠ i in F, trcross18Gap n l (b i) (g i) ≤ 0) : False := by
  have h1 := (trcross18_locate hn hl hx hb hf).1 hs
  have h2 := (trcross18_locate hn hl hy hb hg).2 ht
  have he : x ≤ y := by
    apply le_of_tendsto_of_tendsto hf hg
    filter_upwards [hh,centerlaw18_d_pos hb,(tendsto_nhdsWithin_iff.mp hb).2] with i hi hd hu
    exact (centerlaw18_mono hu hd hi).le
  rw [le_antisymm (he.trans h2) h1] at hf
  rw [le_antisymm h2 (h1.trans he)] at hg
  obtain ⟨i,hp,ha,hc⟩ := ((trcross18_strict hn hl hb hf hg hh).and (hs.and ht)).exists
  exact hp.not_le (hc.trans ha)

end Selection
