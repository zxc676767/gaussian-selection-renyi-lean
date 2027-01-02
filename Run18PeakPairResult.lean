import Run18PeakPairFlat

/-! Uniform exclusion of two large coordinates for every equal-tail law at the cut. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {ι : Type*} {F : Filter ι} {b : ι → ℝ} {u h x t y m s : ℝ}

variable {n : ℕ} {p : Fin (n+1) → ℝ} {j : Fin (n+1)}

variable {r g f : ι → ℝ} {N : ι → ℕ}

variable {a ε : ℝ} {l : ℕ}

theorem peakpair18_result (hc : 1 < c) :
    ∀ᶠ u : ℝ in 𝓝[>] 0, ∀ p : Fin (c+1+1) → ℝ, Law p →
      entropy (1+u) p = peakcut18H c u → TwoPattern p 1 (c+1) → ¬ peakpair18Two p u := by
  have ht := trchart18_limit (c+1) (peakpin18_positive hc.le)
    (b:=fun u => u) (f:=peakcut18H c) tendsto_id (peakcut18_limit hc.le)
  have hm : splitgain18Threshold c / ↑(c+1 : ℕ) < 1 := by
    rw [div_lt_one (by positivity : (0:ℝ) < ↑(c+1 : ℕ)),Nat.cast_add,Nat.cast_one]
    exact (splitgain18_location (by exact_mod_cast hc : 1 < (c:ℝ))).2
  filter_upwards [self_mem_nhdsWithin,(peakcut18_result hc).2,
    ht.eventually (gt_mem_nhds hm)] with u hu he hy
  have hs := (he _).mpr rfl
  exact fun _ => peakpair18_flat hu hs.interior hy

end Selection
