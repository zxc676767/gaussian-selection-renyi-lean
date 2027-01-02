import Run18CenterLawInvert

/-! Every fixed positive normalized level lies uniformly below all entropies bounded away from zero, for small enough excess order. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {ι : Type*} {F : Filter ι} {b : ι → ℝ} {u h x t y m s : ℝ}

variable {n : ℕ} {p : Fin (n+1) → ℝ} {j : Fin (n+1)}

variable {r g f : ι → ℝ} {N : ι → ℕ}

variable {a ε : ℝ} {l : ℕ}

theorem ordouter18_above (he : 0 < ε) (hm : 0 < m) :
    ∀ᶠ u : ℝ in 𝓝[>] 0, ∀ h ≥ ε, m < centerlaw18M u h := by
  have hb : Tendsto (fun u : ℝ => u) (𝓝[>] 0) (𝓝[>] 0) := tendsto_id
  obtain ⟨hi,ht⟩ := centerlaw18_path hm hb (tendsto_const_nhds (x:=m))
  have hl := (tendsto_nhdsWithin_iff.mp ht).1.eventually (gt_mem_nhds he)
  filter_upwards [(tendsto_nhdsWithin_iff.mp hb).2,centerlaw18_d_pos hb,hi,hl]
    with u hu hd hi' hl'
  intro h hh
  exact hi'.symm.trans_lt (centerlaw18_mono hu hd (lt_of_lt_of_le hl' hh))

end Selection
