import Run18ScoreFlatPath
import Run18TailRegionUniform

/-! Uniformity on compact subsets strictly below the limiting transition. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {ι : Type*} {F : Filter ι} {b : ι → ℝ} {u h x t y m s : ℝ}

variable {n : ℕ} {p : Fin (n+1) → ℝ} {j : Fin (n+1)}

variable {r g f : ι → ℝ} {N : ι → ℕ}

variable {a ε : ℝ} {l : ℕ}

variable {c : ℕ}

theorem scoreflat18_uniform (hc : 1 ≤ c) {K : Set ℝ} (hK : IsCompact K)
    (hk : ∀ m ∈ K, 0 < m ∧ m < splitgain18Threshold c) :
    ∀ᶠ u : ℝ in 𝓝[>] 0, ∀ h, centerlaw18M u h ∈ K →
      1 < 1+u ∧ h ∈ Ioo 0 (log 2) ∧
      ∀ p : Fin (c+1+1) → ℝ, Orbit11Opt true (1+u) h p → TwoPattern p 1 (c+1) := by
  apply tailreg18_uniform hK centerlaw18M
  intro G f m hm hG hg
  have hb : Tendsto (fun u : ℝ => u) G (𝓝[>] 0) := tendsto_id.mono_left hG
  obtain ⟨hp,ht⟩ := hk m hm
  filter_upwards [centerlaw18_domain hp hb hg,scoreflat18_path hc hp ht hb hg] with u hu he
  exact ⟨hu.1,hu.2.1,he⟩

end Selection
