import Run18WideRankFull
import Run18WideBandResult

/-! For any fixed support of size at least three, an exact test on all ambient dimensions and all positive entropies, including infeasible sizes. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {ι : Type*} {F : Filter ι} {b : ι → ℝ} {u h x t y m s : ℝ}

variable {n : ℕ} {p : Fin (n+1) → ℝ} {j : Fin (n+1)}

variable {r g f : ι → ℝ} {N : ι → ℕ}

variable {a ε : ℝ} {l : ℕ}

theorem widerank18_result (r : ℕ) :
    ∀ᶠ u : ℝ in 𝓝[>] 0, ∀ n : ℕ, ∀ h > (0:ℝ),
      r+3 ∈ trsupp18Sizes n u h ↔ r+2 ≤ n ∧
        h ∈ Icc (rateuniversal18H r u)
          (if n = r+2 then log ↑(r+3 : ℕ) else rateuniversal18H (r+1) u) := by
  filter_upwards [widerank18_full r,wideband18_result r,self_mem_nhdsWithin]
    with u hf hb hu
  intro n h hh
  rcases lt_trichotomy n (r+2) with hn|hn|hn
  · constructor
    · intro hk
      have := (widerank18_bounds hu hh hk).2.1
      omega
    exact fun hz => (hn.not_le hz.1).elim
  · subst n
    rw [if_pos rfl,and_iff_right (le_refl _)]
    exact hf h hh
  rw [if_neg hn.ne',and_iff_right hn.le]
  exact hb.2 n hn h hh

end Selection
