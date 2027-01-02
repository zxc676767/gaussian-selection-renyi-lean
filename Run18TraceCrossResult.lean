import Run18TraceCrossSingle
import Run18TraceCrossUniform

/-! For any fixed pair of follower counts there is at most one equality on an arbitrary positive compact set, at all sufficiently small positive orders above one. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {ι : Type*} {F : Filter ι} {b : ι → ℝ} {u h x t y m s : ℝ}

variable {n : ℕ} {p : Fin (n+1) → ℝ} {j : Fin (n+1)}

variable {r g f : ι → ℝ} {N : ι → ℕ}

variable {a ε : ℝ} {l : ℕ}

theorem trcross18_eventually (hn : 0 < n) (hl : n < l)
    {K : Set ℝ} (hK : IsCompact K) (hk : ∀ m ∈ K, 0 < m) :
    ∀ᶠ u : ℝ in 𝓝[>] 0, trcross18Single n l u K := by
  have hb : Tendsto (fun u : ℝ => u) (𝓝[>] 0) (𝓝[>] 0) := tendsto_id
  filter_upwards [trcross18_uniform hn hl hK hk,
    (centerlaw18_escape hb).eventually (eventually_gt_atTop 0)] with u hs hu
  intro x y hx hy hxy he
  have hv := hs x y hx hy hxy (sub_nonneg.mpr ((tailcurve18_order l n u x hu).mpr he))
  exact lt_of_not_ge fun hh => hv.not_le (sub_nonpos.mpr ((tailcurve18_order n l u y hu).mpr hh))

theorem trcross18_result (hn : 0 < n) (hl : n < l)
    {K : Set ℝ} (hK : IsCompact K) (hk : ∀ m ∈ K, 0 < m) :
    ∃ δ > (0:ℝ), ∀ u ∈ Ioo 0 δ, trcross18Single n l u K ∧
      {h | centerlaw18M u h ∈ K ∧ tailbr18W n (1+u) h = tailbr18W l (1+u) h}.Subsingleton := by
  obtain ⟨δ,hd,he⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (trcross18_eventually hn hl hK hk)
  exact ⟨δ,hd,fun _ hu => ⟨he hu,trcross18_unique (he hu)⟩⟩

end Selection
