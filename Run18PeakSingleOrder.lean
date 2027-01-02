import Run18PeakSingleExclude

/-! Uniform exclusion over all ordered entropy pairs. A tie between the two shapes can occur at most once. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {ι : Type*} {F : Filter ι} {b : ι → ℝ} {u h x t y m s : ℝ}

variable {n : ℕ} {p : Fin (n+1) → ℝ} {j : Fin (n+1)}

variable {r g f : ι → ℝ} {N : ι → ℕ}

variable {a ε : ℝ} {l : ℕ}

variable {c : ℕ}

def peaksingle18Order (c : ℕ) (u : ℝ) :=
  ∀ x y : ℝ, 0 < x → x < y → y ≤ log 2 → peakpin18Split c u x → ¬ peakpin18Flat c u y

theorem peaksingle18_order (hc : 1 < c) :
    ∀ᶠ u : ℝ in 𝓝[>] 0, peaksingle18Order c u := by
  let B (u : ℝ) (z : ℝ × ℝ) :=
    0 < z.1 ∧ z.1 < z.2 ∧ z.2 ≤ log 2 ∧ peakpin18Split c u z.1 ∧ peakpin18Flat c u z.2
  have hf : ∀ᶠ u : ℝ in 𝓝[>] 0, ∀ z, B u z → False := by
    apply tailflat18_filter
    intro G _ hG z hz
    exact peaksingle18_exclude (b:=fun u => u) (f:=fun u => (z u).1)
      (g:=fun u => (z u).2) hc (tendsto_id.mono_left hG) hz
  filter_upwards [hf] with u h
  exact fun x y hx hxy hy hs ht => h (x,y) ⟨hx,hxy,hy,hs,ht⟩

theorem peaksingle18_ties (ho : peaksingle18Order c u) :
    {h ∈ Ioc 0 (log 2) | peakpin18Flat c u h ∧ peakpin18Split c u h}.Subsingleton := by
  rintro x ⟨hx,hx',hs⟩ y ⟨hy,hy',ht⟩
  exact le_antisymm (le_of_not_gt fun h => ho y x hy.1 h hx.2 ht hx')
    (le_of_not_gt fun h => ho x y hx.1 h hy.2 hs hy')

end Selection
