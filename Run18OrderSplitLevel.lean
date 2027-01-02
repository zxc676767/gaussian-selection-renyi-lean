import Run18TailSplitUniform
import Run18OrderUpperResult

/-! The compact comparison at one prescribed mass level supplies an interval of orders that also preserves the positive normalizer. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {ι : Type*} {F : Filter ι} {b : ι → ℝ} {u h x t y m s : ℝ}

variable {n : ℕ} {p : Fin (n+1) → ℝ} {j : Fin (n+1)}

variable {r g f : ι → ℝ} {N : ι → ℕ}

variable {a ε : ℝ} {l : ℕ}

variable {c : ℕ}

def ordsplit18All (c : ℕ) (u h : ℝ) :=
  ∀ p : Fin (c+1+1) → ℝ, Orbit11Opt true (1+u) h p → tailsplit18Shape p

def ordsplit18Base (c : ℕ) (m t : ℝ) :=
  ∀ u ∈ Ioc 0 t, 0 < centerlaw18D u ∧ ∀ h, centerlaw18M u h = m → ordsplit18All c u h

theorem ordsplit18_base (hc : 1 ≤ c) (hm : 0 < m) (ht : splitgain18Threshold c < m) :
    ∃ t > 0, ordsplit18Base c m t := by
  have hb : Tendsto (fun u : ℝ => u) (𝓝[>] 0) (𝓝[>] 0) := tendsto_id
  have hh := tailsplit18_uniform hc (K:={m}) isCompact_singleton (by
    intro z hz
    rw [Set.mem_singleton_iff] at hz
    exact hz.symm ▸ And.intro hm ht)
  obtain ⟨t,hp,hf⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp ((centerlaw18_d_pos hb).and hh)
  exact ⟨t,hp,fun _ hu => ⟨(hf hu).1,fun h he => ((hf hu).2 h he).2.2⟩⟩

end Selection
