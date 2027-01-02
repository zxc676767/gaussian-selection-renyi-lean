import Run18PeakSingleChoose
import Run18PeakFitResult
import Run18PeakSlopeResult

/-! No reverse path of maximizing shapes can approach order one in dimension at least four. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {ι : Type*} {F : Filter ι} {b : ι → ℝ} {u h x t y m s : ℝ}

variable {n : ℕ} {p : Fin (n+1) → ℝ} {j : Fin (n+1)}

variable {r g f : ι → ℝ} {N : ι → ℕ}

variable {a ε : ℝ} {l : ℕ}

variable {c : ℕ}

theorem peaksingle18_exclude [F.NeBot] (hc : 1 < c) (hb : Tendsto b F (𝓝[>] 0))
    (hv : ∀ᶠ k in F, 0 < f k ∧ f k < g k ∧ g k ≤ log 2 ∧
      peakpin18Split c (b k) (f k) ∧ peakpin18Flat c (b k) (g k)) : False := by
  have hp := peakpin18_positive hc.le
  obtain ⟨hf,hg⟩ := peakpin18_result hc.le hb
    (hv.mono fun _ H => ⟨H.1,H.2.1.le,H.2.2⟩)
  obtain ⟨P,I,J,hs⟩ := peaksingle18_choose hc.le hp hb hf (hv.mono fun _ H => H.2.2.2.1)
  have ht := peaksep18_result hc.le hp hb hf hs
  have H : PeakReach18Data P I J b f F (splitgain18Threshold c)
      (splitgain18Big c (splitgain18Threshold c)) := by
    refine ⟨hp,zero_lt_one.trans (peakslope18_big hc le_rfl),hb,hf,ht,?_⟩
    filter_upwards [hs] with k h
    exact ⟨h.1.1,h.1.2.1,h.2.2.tail_first,fun e => h.2.2.lt.ne (congrArg _ e)⟩
  obtain ⟨Q,hq,hlim⟩ := H.fit hg (hv.mono fun _ h => h.2.1)
  obtain ⟨L,hl,hw⟩ := peakslope18_result hc hb hv
  obtain ⟨k,h1,h2,h3,h4⟩ :=
    (hs.and (hq.and (hw.and (hlim.eventually (lt_mem_nhds hl))))).exists
  exact lt_asymm (h3 _ _ h1.1 h2.1 h2.2) h4

end Selection
