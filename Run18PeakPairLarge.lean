import Run18PeakPairResult

/-! A shrinking band about the cut suffices for a uniform lower bound on the second largest probability of some split winner. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {ι : Type*} {F : Filter ι} {b : ι → ℝ} {u h x t y m s : ℝ}

variable {n : ℕ} {p : Fin (n+1) → ℝ} {j : Fin (n+1)}

variable {r g f : ι → ℝ} {N : ι → ℕ}

variable {a ε : ℝ} {l : ℕ}

def peakpair18Win (c : ℕ) (u h : ℝ) :=
  ∃ p : Fin (c+1+1) → ℝ, peakpair18Two p u ∧ Orbit11Opt true (1+u) h p

theorem peakpair18_large (hc : 1 < c) :
    ∀ᶠ u : ℝ in 𝓝[>] 0, ∀ h, |centerlaw18M u h - centerlaw18M u (peakcut18H c u)| < u →
      peakpin18Split c u h → peakpair18Win c u h := by
  let B (u h : ℝ) := |centerlaw18M u h - centerlaw18M u (peakcut18H c u)| < u ∧
    peakpin18Split c u h ∧ ¬ peakpair18Win c u h
  have hf : ∀ᶠ u : ℝ in 𝓝[>] 0, ∀ h, B u h → False := by
    apply tailflat18_filter
    intro G _ hG z hz
    have hb : Tendsto (fun u => u) G (𝓝[>] (0:ℝ)) := tendsto_id.mono_left hG
    have h0 := (tendsto_nhdsWithin_iff.mp hb).1
    have hm := (peakcut18_limit hc.le).mono_left hG
    have hl : Tendsto (fun u => centerlaw18M u (z u)) G (𝓝 (splitgain18Threshold c)) := by
      have h1 := hm.sub h0
      have h2 := hm.add h0
      rw [sub_zero] at h1
      rw [add_zero] at h2
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h1 h2 ?_ ?_
      · filter_upwards [hz] with u h
        linarith only [(abs_lt.mp h.1).1]
      · filter_upwards [hz] with u h
        linarith only [(abs_lt.mp h.1).2]
    have hp := peakpin18_positive hc.le
    obtain ⟨P,I,J,hs⟩ := peaksingle18_choose hc.le hp hb hl (hz.mono fun _ h => h.2.1)
    have ht := (peaksep18_result hc.le hp hb hl hs).eventually
      (lt_mem_nhds (peakslope18_big hc le_rfl))
    obtain ⟨u,hh,⟨ho,_,hj⟩,hy⟩ := (hz.and (hs.and ht)).exists
    have hv : centerlaw18R u < P u (J u) := by
      simpa only [one_mul] using (lt_div_iff₀ (centerlaw18_radius u)).mp hy
    exact hh.2.2 ⟨P u,⟨I u,J u,fun e => hj.lt.ne (congrArg (P u) e),
      (hv.trans hj.lt).le,hv.le⟩,ho⟩
  filter_upwards [hf] with u H
  exact fun h hx hs => Classical.byContradiction fun hn => H h ⟨hx,hs,hn⟩

end Selection
