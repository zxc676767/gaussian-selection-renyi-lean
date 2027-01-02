import Run18WideRankBounds
import Run18WideWindowResult
import Run18WideBandBelow

/-! No strict support decrease can land on a prescribed support size in any dimension once the order is sufficiently close to one. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {ι : Type*} {F : Filter ι} {b : ι → ℝ} {u h x t y m s : ℝ}

variable {n : ℕ} {p : Fin (n+1) → ℝ} {j : Fin (n+1)}

variable {r g f : ι → ℝ} {N : ι → ℕ}

variable {a ε : ℝ} {l : ℕ}

theorem wideescape18_size (k : ℕ) :
    ∀ᶠ u : ℝ in 𝓝[>] 0, ∀ (n : ℕ) (x y : ℝ), 0 < x → x < y →
      ∀ j ∈ trsupp18Sizes n u x, k ∈ trsupp18Sizes n u y → j ≤ k := by
  let r := k-2
  filter_upwards [widewindow18_result r,wideband18_below r,self_mem_nhdsWithin]
    with u hw hb hu
  intro n x y hx hxy j hj hk
  have hk' := (widerank18_bounds hu (hx.trans hxy) hk).1
  have hj' := (widerank18_bounds hu hx hj).2.1
  have he : k = r+2 := by dsimp [r]; omega
  by_contra! hlt
  have hn : r+2 ≤ n := by omega
  have hy := (hw.2 n hn y (hx.trans hxy)).1.mp ⟨k,hk,he.le⟩
  have := hb n hn x hx (hxy.trans_le hy) j hj
  omega

end Selection
