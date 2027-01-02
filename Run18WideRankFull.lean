import Run18WideRankBounds
import Run18WideBandBelow
import Run18WideWindowHigh

/-! In the smallest fitting dimension, a given full support wins from its entrance entropy through the uniform law, with both endpoints included. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {ι : Type*} {F : Filter ι} {b : ι → ℝ} {u h x t y m s : ℝ}

variable {n : ℕ} {p : Fin (n+1) → ℝ} {j : Fin (n+1)}

variable {r g f : ι → ℝ} {N : ι → ℕ}

variable {a ε : ℝ} {l : ℕ}

theorem widerank18_full (r : ℕ) :
    ∀ᶠ u : ℝ in 𝓝[>] 0, ∀ h > (0:ℝ),
      r+3 ∈ trsupp18Sizes (r+2) u h ↔
      h ∈ Icc (rateuniversal18H r u) (log ↑(r+3 : ℕ)) := by
  filter_upwards [wideband18_below r,widewindow18_high r,wideevent18_result r,
    self_mem_nhdsWithin] with u hb ha ht hu
  intro h hh
  constructor
  · intro hk
    refine ⟨le_of_not_gt fun hx => ?_,(widerank18_bounds hu hh hk).2.2⟩
    have := hb (r+2) le_rfl h hh hx (r+3) hk
    omega
  rintro ⟨hl,hr⟩
  rcases hl.eq_or_lt with he|he
  · rw [← he,(ht.2 (r+2) le_rfl).1.1]
    exact Or.inr rfl
  obtain ⟨k,hk⟩ := widerank18_exists (n:=r+2) hu ⟨hh,hr⟩
  have hs := (ha h hh he).2 _ le_rfl k hk
  have hc := (widerank18_bounds hu hh hk).2.1
  rwa [show r+3 = k by omega]

end Selection
