import Run18PeakSlopeGap
import Run18PeakSlopeBound

/-! For a hypothetical reverse ordering, every feasible comparison beginning at any maximizer falls short of the predicted split slope by a fixed positive amount. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {ι : Type*} {F : Filter ι} {b : ι → ℝ} {u h x t y m s : ℝ}

variable {n : ℕ} {p : Fin (n+1) → ℝ} {j : Fin (n+1)}

variable {r g f : ι → ℝ} {N : ι → ℕ}

variable {a ε : ℝ} {l : ℕ}

variable {c : ℕ}

theorem peakslope18_result (hc : 1 < c) (hb : Tendsto b F (𝓝[>] 0))
    (hv : ∀ᶠ i in F, 0 < f i ∧ f i < g i ∧ g i ≤ log 2 ∧
      peakpin18Split c (b i) (f i) ∧ peakpin18Flat c (b i) (g i)) :
    ∃ L < (log (splitgain18Big c (splitgain18Threshold c)))^2 * tailtay18C,
      ∀ᶠ i in F, ∀ P Q : Fin (c+1+1) → ℝ,
        Orbit11Opt true (1+b i) (f i) P → Law Q → entropy (1+b i) Q = g i →
          peakslope18S (b i) (f i) (g i) P Q < L := by
  obtain ⟨hf,hg⟩ := peakpin18_result hc.le hb
    (hv.mono fun _ H => ⟨H.1,H.2.1.le,H.2.2⟩)
  obtain ⟨L,hl,ht⟩ := exists_between (peakslope18_gap hc (le_refl _))
  have hp := peakpin18_positive hc.le
  have hs := trchart18_result (c+1) hp hb hf hg (hv.mono fun _ H => H.2.1)
  refine ⟨L,ht,?_⟩
  filter_upwards [hv,centerlaw18_domain hp hb hf,centerlaw18_domain hp hb hg,
    (tendsto_nhdsWithin_iff.mp hb).2,centerlaw18_d_pos hb,
    hs.eventually (gt_mem_nhds hl)] with i H hx hy hu hd h
  intro P Q ho hq he
  exact (peakslope18_bound hu hd hx.2.1 hy.2.1 H.2.1 ho hq he H.2.2.2.2).trans_lt h

end Selection
