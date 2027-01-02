import Run18WideEscapeFinite
import Run18WideAllResult

/-! For every fixed row the two entropies of any support reversal lie above its limiting mass. The later support also exceeds the row. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {ι : Type*} {F : Filter ι} {b : ι → ℝ} {u h x t y m s : ℝ}

variable {n : ℕ} {p : Fin (n+1) → ℝ} {j : Fin (n+1)}

variable {r g f : ι → ℝ} {N : ι → ℕ}

variable {a ε : ℝ} {l : ℕ}

theorem wideescape18_mass (r : ℕ) :
    ∀ᶠ u : ℝ in 𝓝[>] 0, ∀ (n : ℕ) (x y : ℝ), 0 < x → x < y →
      ∀ j ∈ trsupp18Sizes n u x, ∀ k ∈ trsupp18Sizes n u y, k < j →
        r+2 < k ∧ rung18Next (r+1) < centerlaw18M u x ∧ centerlaw18M u x < centerlaw18M u y := by
  have hb : Tendsto (fun u : ℝ => u) (𝓝[>] 0) (𝓝[>] 0) := tendsto_id
  filter_upwards [wideescape18_finite (r+2),wideall18_bound r,
    centerlaw18_d_pos hb,self_mem_nhdsWithin] with u hf hw hd hu
  intro n x y hx hxy j hj k hk hl
  have hs := hf n x y hx hxy j hj k hk hl
  refine ⟨hs,lt_of_not_ge fun hm => ?_,centerlaw18_mono hu hd hxy⟩
  have hn := (widerank18_bounds hu hx hj).2.1
  obtain ⟨p,hp,rfl⟩ := hj
  exact (hs.trans hl).not_le ((hw x hx hm).2 n (by omega) p hp)

end Selection
