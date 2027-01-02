import Run18PeakPinBase

/-! For every level above the limiting threshold, no full equal-tail maximizer survives at that level or higher through entropy log two. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {ι : Type*} {F : Filter ι} {b : ι → ℝ} {u h x t y m s : ℝ}

variable {n : ℕ} {p : Fin (n+1) → ℝ} {j : Fin (n+1)}

variable {r g f : ι → ℝ} {N : ι → ℕ}

variable {a ε : ℝ} {l : ℕ}

variable {c : ℕ}

theorem peakpin18_upper (hc : 1 ≤ c) (ht : splitgain18Threshold c < m)
    (hb : Tendsto b F (𝓝[>] 0)) :
    ∀ᶠ i in F, ∀ h ∈ Ioc 0 (log 2), peakpin18Flat c (b i) h → centerlaw18M (b i) h < m := by
  have hr := hb.eventually (ordsplit18_whole hc ((peakpin18_positive hc).trans ht) ht)
  filter_upwards [hr] with i hi
  rintro h hh ⟨p,hp,H⟩
  exact lt_of_not_ge fun e => ordmax18_not (hi h hh e p hp) H

end Selection
