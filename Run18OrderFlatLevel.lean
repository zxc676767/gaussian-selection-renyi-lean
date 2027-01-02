import Run18ScoreFlatUniform
import Run18CenterLawInvert

/-! At one subcritical mass, uniformity gives a common positive order interval and a realizing entropy. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {ι : Type*} {F : Filter ι} {b : ι → ℝ} {u h x t y m s : ℝ}

variable {n : ℕ} {p : Fin (n+1) → ℝ} {j : Fin (n+1)}

variable {r g f : ι → ℝ} {N : ι → ℕ}

variable {a ε : ℝ} {l : ℕ}

variable {c : ℕ}

def ordflat18Base (c : ℕ) (m t : ℝ) :=
  ∀ u ∈ Ioc 0 t, 0 < centerlaw18D u ∧
    (∃ h ∈ Ioo 0 (log 2), centerlaw18M u h = m) ∧
    ∀ h, centerlaw18M u h = m →
      ∀ p : Fin (c+1+1) → ℝ, Orbit11Opt true (1+u) h p → TwoPattern p 1 (c+1)

theorem ordflat18_base (hc : 1 ≤ c) (hm : 0 < m) (ht : m < splitgain18Threshold c) :
    ∃ t > 0, ordflat18Base c m t := by
  have hb : Tendsto (fun u : ℝ => u) (𝓝[>] 0) (𝓝[>] 0) := tendsto_id
  have hh := scoreflat18_uniform hc (K:={m}) isCompact_singleton (by
    intro z hz
    rw [Set.mem_singleton_iff] at hz
    exact hz.symm ▸ And.intro hm ht)
  have he := (centerlaw18_path (g:=fun _ => m) hm hb tendsto_const_nhds).1
  obtain ⟨t,hp,hf⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp
    ((centerlaw18_d_pos hb).and (hh.and he))
  refine ⟨t,hp,?_⟩
  intro u hu
  obtain ⟨hd,hw,hs⟩ := hf hu
  exact ⟨hd,⟨_,(hw _ hs).2.1,hs⟩,fun h he => (hw h he).2.2⟩

end Selection
