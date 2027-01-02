import Run18WideBandOrder
import Run18WideWindowLow

/-! Strictly below a fixed event all minimizers have support at most the smaller of the two support sizes at that event. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {ι : Type*} {F : Filter ι} {b : ι → ℝ} {u h x t y m s : ℝ}

variable {n : ℕ} {p : Fin (n+1) → ℝ} {j : Fin (n+1)}

variable {r g f : ι → ℝ} {N : ι → ℕ}

variable {a ε : ℝ} {l : ℕ}

theorem wideband18_below (r : ℕ) :
    ∀ᶠ u : ℝ in 𝓝[>] 0, ∀ n ≥ r+2, ∀ h > (0:ℝ), h < rateuniversal18H r u →
      ∀ k ∈ trsupp18Sizes n u h, k ≤ r+2 := by
  filter_upwards [widewindow18_low r,wideevent18_result r] with u ht he
  intro n hn h hp hh k hk
  have hl := (ht h hp hh.le n hn).2.2.1
  have hr := (ht _ he.1.1 le_rfl n hn).2.2.1
  have hw : r+2 ∈ trsupp18Sizes n u (rateuniversal18H r u) := by
    rw [(he.2 n hn).1.1]
    exact Or.inl rfl
  rw [hl] at hk
  rw [hr] at hw
  exact wideband18_order hh hk hw

end Selection
