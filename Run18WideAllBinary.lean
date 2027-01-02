import Run18WideAllBase
import Run18ThinBandDomain
import Run18OrderPathResult

/-! Moving along binary laws extends the conclusion uniformly down to every positive entropy below the first limiting mass. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {ι : Type*} {F : Filter ι} {b : ι → ℝ} {u h x t y m s : ℝ}

variable {n : ℕ} {p : Fin (n+1) → ℝ} {j : Fin (n+1)}

variable {r g f : ι → ℝ} {N : ι → ℕ}

variable {a ε : ℝ} {l : ℕ}

theorem wideall18_binary :
    ∀ᶠ u : ℝ in 𝓝[>] 0, ∀ h > (0:ℝ), centerlaw18M u h ≤ rung18Next 1 →
      h ∈ Ioo 0 (log 2) ∧ ∀ n : ℕ, 0 < n →
      tailflat18Class n (1+u) h 1 := by
  have hp : 0 < rung18Next 1 := rung18_positive Nat.one_pos (Nat.succ_pos _)
  have hb : Tendsto (fun u : ℝ => u) (𝓝[>] 0) (𝓝[>] 0) := tendsto_id
  obtain ⟨b,hb',hw⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp
    ((centerlaw18_d_pos hb).and (wideall18_base))
  filter_upwards [thinband18_domain hp,Ioo_mem_nhdsGT hb'] with u hi hu
  intro h hh hm
  have hd := hi h hh hm
  refine ⟨hd,?_⟩
  intro n hn
  letI : NeZero n := ⟨hn.ne'⟩
  rcases hm.eq_or_lt with hx|hx
  · exact (hw (show u ∈ Ioc 0 b from ⟨hu.1,hu.2.le⟩)).2 n hn h hx
  obtain ⟨hl,ha,H,_⟩ := tailbr18_feasible Nat.one_pos hn (lt_add_of_pos_right _ hu.1) hd
  obtain ⟨v,hv,hv'⟩ := ordpath18_result hu.1 hp
    (fun w h => (hw (show w ∈ Ioc 0 b from ⟨h.1,h.2.trans hu.2.le⟩)).1) hl ha hh hx
  have hc := (hw (show v ∈ Ioc 0 b from ⟨hv.1,(hv.2.trans hu.2).le⟩)).2 n hn _ hv'
  exact ordmove18_binary hu.1 hv.1 hv.2 hd hl ha H hc

end Selection
