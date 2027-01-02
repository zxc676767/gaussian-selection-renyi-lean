import Run18PeakCutShape
import Run18PeakCutLimit

/-! Unique entropy threshold separating the two shapes in every fixed dimension at least four for orders close to one. Endpoint equality is left open here. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {ι : Type*} {F : Filter ι} {b : ι → ℝ} {u h x t y m s : ℝ}

variable {n : ℕ} {p : Fin (n+1) → ℝ} {j : Fin (n+1)}

variable {r g f : ι → ℝ} {N : ι → ℕ}

variable {a ε : ℝ} {l : ℕ}

variable {c : ℕ}

theorem PeakCut18Shape.unique {z : ℝ} (hs : PeakCut18Shape c u s)
    (hz : PeakCut18Shape c u z) : s = z := by
  have h (x y : ℝ) (hx : PeakCut18Shape c u x) (hy : PeakCut18Shape c u y) : y ≤ x := by
    by_contra! hl
    obtain ⟨w,hw,ht⟩ := exists_between hl
    have h1 := hx.above w ⟨hw,(ht.trans hy.interior.2).le⟩
    have h2 := hy.below w ⟨hx.interior.1.trans hw,ht⟩
    exact h1.2.1 h2.1
  exact le_antisymm (h _ _ hz hs) (h _ _ hs hz)

theorem peakcut18_result (hc : 1 < c) :
    Tendsto (fun u => centerlaw18M u (peakcut18H c u))
      (𝓝[>] (0:ℝ)) (𝓝 (splitgain18Threshold c)) ∧
      ∀ᶠ u : ℝ in 𝓝[>] 0, ∀ s : ℝ, PeakCut18Shape c u s ↔ s = peakcut18H c u := by
  refine ⟨peakcut18_limit hc.le,?_⟩
  filter_upwards [self_mem_nhdsWithin,peaksingle18_order hc,peakcut18_ends hc.le] with u hu ho he
  have hs := peakcut18_shape hc.le hu ho he.1 he.2
  exact fun _ => ⟨fun h => PeakCut18Shape.unique h hs,fun e => e.symm ▸ hs⟩

end Selection
