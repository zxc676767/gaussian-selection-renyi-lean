import Run18WideEscapeSize

/-! Uniform exclusion of every bounded landing support for a reversal, independently of the dimension and both entropies. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {ι : Type*} {F : Filter ι} {b : ι → ℝ} {u h x t y m s : ℝ}

variable {n : ℕ} {p : Fin (n+1) → ℝ} {j : Fin (n+1)}

variable {r g f : ι → ℝ} {N : ι → ℕ}

variable {a ε : ℝ} {l : ℕ}

theorem wideescape18_finite (d : ℕ) :
    ∀ᶠ u : ℝ in 𝓝[>] 0, ∀ (n : ℕ) (x y : ℝ), 0 < x → x < y →
      ∀ j ∈ trsupp18Sizes n u x, ∀ k ∈ trsupp18Sizes n u y, k < j → d < k := by
  have he : ∀ᶠ u : ℝ in 𝓝[>] 0, ∀ k : Fin (d+1), ∀ (n : ℕ) (x y : ℝ),
      0 < x → x < y → ∀ j ∈ trsupp18Sizes n u x, k.val ∈ trsupp18Sizes n u y →
      j ≤ k.val := eventually_all.mpr fun k => wideescape18_size k.val
  filter_upwards [he] with u hu
  intro n x y hx hxy j hj k hk hl
  by_contra! hb
  exact hl.not_le (hu ⟨k,by omega⟩ n x y hx hxy j hj hk)

end Selection
