import Run18PeakRightClosed
import Run18PeakPairLarge

/-! A right neighborhood of the cut always supplies a maximizing law with two coordinates at least as large as the scale. Closedness passes this property to the cut itself. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {ι : Type*} {F : Filter ι} {b : ι → ℝ} {u h x t y m s : ℝ}

variable {n : ℕ} {p : Fin (n+1) → ℝ} {j : Fin (n+1)}

variable {r g f : ι → ℝ} {N : ι → ℕ}

variable {a ε : ℝ} {l : ℕ}

theorem peakright18_near (hc : 1 < c) :
    ∀ᶠ u : ℝ in 𝓝[>] 0, ∀ᶠ h in 𝓝[>] (peakcut18H c u), peakpair18Win c u h := by
  filter_upwards [self_mem_nhdsWithin,(peakcut18_result hc).2,peakpair18_large hc] with u hu he hl
  have hs := (he _).mpr rfl
  have ht : Continuous (centerlaw18M u) := by
    unfold centerlaw18M
    fun_prop
  have hm : ∀ᶠ h in 𝓝[>] (peakcut18H c u),
      |centerlaw18M u h - centerlaw18M u (peakcut18H c u)| < u := by
    simpa only [Metric.ball,mem_setOf_eq,Real.dist_eq] using
      (ht.continuousWithinAt (s:=Ioi (peakcut18H c u)) (x:=peakcut18H c u)).tendsto.eventually
        (Metric.ball_mem_nhds (centerlaw18M u (peakcut18H c u)) (show 0 < u from hu))
  filter_upwards [hm,Ioc_mem_nhdsGT hs.interior.2] with h hx hy
  exact hl h hx (hs.above h hy).1

theorem peakright18_win (hc : 1 < c) :
    ∀ᶠ u : ℝ in 𝓝[>] 0, peakpair18Win c u (peakcut18H c u) := by
  filter_upwards [self_mem_nhdsWithin,peakright18_near hc] with u hu he
  exact peakright18_closed (lt_add_of_pos_right _ (show 0 < u from hu))
    (peakpair18_closed (c+1) u) he

end Selection
