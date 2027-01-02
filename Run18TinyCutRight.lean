import Run18RateWindowResult

/-! The actual transition is strictly to the right of the limiting mass, so the limiting endpoint can be included. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {ι : Type*} {F : Filter ι} {b : ι → ℝ} {u h x t y m s : ℝ}

variable {n : ℕ} {p : Fin (n+1) → ℝ} {j : Fin (n+1)}

variable {r g f : ι → ℝ} {N : ι → ℕ}

variable {a ε : ℝ} {l : ℕ}

theorem tinycut18_right (r : ℕ) :
    ∀ᶠ u : ℝ in 𝓝[>] 0, ∀ h, centerlaw18M u h ≤ rung18Next (r+1) →
      h < rateuniversal18H r u := by
  have hb : Tendsto (fun u : ℝ => u) (𝓝[>] 0) (𝓝[>] 0) := tendsto_id
  have hp : 0 < rung18Next (r+1) := rung18_positive (Nat.succ_pos _) (Nat.succ_pos _)
  filter_upwards [self_mem_nhdsWithin,centerlaw18_d_pos hb,ratescale18_pos hb,
    (rateuniversal18_relative r).eventually (lt_mem_nhds ratedil18_positive)]
    with u hu hd hr he
  intro h hh
  exact (centerlaw18_mono hu hd).lt_iff_lt.mp (hh.trans_lt
    (sub_pos.mp ((div_pos_iff_of_pos_right (mul_pos hr hp)).mp he)))

end Selection
