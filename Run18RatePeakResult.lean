import Run18RatePeakLimit
import Run18PeakRightResult

/-! The genuine maximizing threshold moves to the right with a positive relative coefficient. Both maximizing shapes coexist there. All assertions refer to the same entropy. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {ι : Type*} {F : Filter ι} {b : ι → ℝ} {u h x t y m s : ℝ}

variable {n : ℕ} {p : Fin (n+1) → ℝ} {j : Fin (n+1)}

variable {r g f : ι → ℝ} {N : ι → ℕ}

variable {a ε : ℝ} {l : ℕ}

variable {c : ℕ}

theorem ratepeak18_relative (hc : 1 < c) :
    Tendsto (fun u => (centerlaw18M u (peakcut18H c u) - splitgain18Threshold c) /
      (ratescale18R u * splitgain18Threshold c)) (𝓝[>] 0) (𝓝 ratedil18K) := by
  have ht := (ratepeak18_limit hc).div_const (splitgain18Threshold c)
  rw [mul_div_cancel_right₀ _ (peakpin18_positive hc.le).ne'] at ht
  simpa only [div_div] using ht

theorem ratepeak18_result (hc : 1 < c) (he : 0 < ε) :
    ∀ᶠ u : ℝ in 𝓝[>] 0, ∃! s : ℝ,
      PeakCut18Shape c u s ∧ peakpin18Flat c u s ∧ peakpin18Split c u s ∧
      splitgain18Threshold c < centerlaw18M u s ∧
      |(centerlaw18M u s - splitgain18Threshold c) /
        (ratescale18R u * splitgain18Threshold c) - ratedil18K| < ε ∧
      ∀ h ∈ Ioc (0:ℝ) (log 2), (peakpin18Flat c u h ↔ h ≤ s) ∧
        (peakpin18Split c u h ↔ s ≤ h) := by
  have hb : Tendsto (fun u : ℝ => u) (𝓝[>] 0) (𝓝[>] 0) := tendsto_id
  have ht := ratepeak18_relative hc
  filter_upwards [peakright18_result hc,(peakcut18_result hc).2,ratescale18_pos hb,
    ht.eventually (lt_mem_nhds ratedil18_positive),ht.eventually (Metric.ball_mem_nhds _ he)]
    with u hs hu hr hq ha
  have hi := hs.1.interior
  have hf := hs.2 _ ⟨hi.1,hi.2.le⟩
  rw [Real.dist_eq] at ha
  exact ⟨peakcut18H c u,⟨hs.1,hf.1.mpr le_rfl,hf.2.mpr le_rfl,
    sub_pos.mp ((div_pos_iff_of_pos_right (mul_pos hr (peakpin18_positive hc.le))).mp hq),
    ha,hs.2⟩,fun s h => (hu s).mp h.1⟩

end Selection
