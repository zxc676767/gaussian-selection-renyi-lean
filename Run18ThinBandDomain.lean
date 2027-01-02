import Run18CenterLawInvert

/-! A fixed upper bound on the centered mass keeps all positive entropies below the binary maximum. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {ι : Type*} {F : Filter ι} {b : ι → ℝ} {u h x t y m s : ℝ}

variable {n : ℕ} {p : Fin (n+1) → ℝ} {j : Fin (n+1)}

variable {r g f : ι → ℝ} {N : ι → ℕ}

variable {a ε : ℝ} {l : ℕ}

theorem thinband18_domain (hp : 0 < m) :
    ∀ᶠ u : ℝ in 𝓝[>] 0, ∀ h > (0:ℝ), centerlaw18M u h ≤ m → h ∈ Ioo 0 (log 2) := by
  have hb : Tendsto (fun u : ℝ => u) (𝓝[>] 0) (𝓝[>] 0) := tendsto_id
  obtain ⟨he,ht⟩ := centerlaw18_path hp hb (g:=fun _ => m) tendsto_const_nhds
  have hx : 0 < log 2 := Real.log_pos (by norm_num)
  filter_upwards [self_mem_nhdsWithin,centerlaw18_d_pos hb,he,
    (tendsto_nhdsWithin_iff.mp ht).1.eventually (gt_mem_nhds hx)] with u hu hd hv hs
  intro h hh hm
  exact ⟨hh,((centerlaw18_mono hu hd).le_iff_le.mp (hm.trans_eq hv.symm)).trans_lt hs⟩

end Selection
