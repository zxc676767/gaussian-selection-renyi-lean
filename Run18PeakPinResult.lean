import Run18PeakPinUpper
import Run18PeakPinLower

/-! Both masses in any putative reverse ordering converge to the same threshold. This also covers coexistence on one entropy fiber. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {ι : Type*} {F : Filter ι} {b : ι → ℝ} {u h x t y m s : ℝ}

variable {n : ℕ} {p : Fin (n+1) → ℝ} {j : Fin (n+1)}

variable {r g f : ι → ℝ} {N : ι → ℕ}

variable {a ε : ℝ} {l : ℕ}

variable {c : ℕ}

theorem peakpin18_result (hc : 1 ≤ c) (hb : Tendsto b F (𝓝[>] 0))
    (hv : ∀ᶠ i in F, 0 < f i ∧ f i ≤ g i ∧ g i ≤ log 2 ∧
      peakpin18Split c (b i) (f i) ∧ peakpin18Flat c (b i) (g i)) :
    Tendsto (fun i => centerlaw18M (b i) (f i)) F (𝓝 (splitgain18Threshold c)) ∧
      Tendsto (fun i => centerlaw18M (b i) (g i)) F (𝓝 (splitgain18Threshold c)) := by
  have hl (x : ℝ) (hx : x < splitgain18Threshold c) :
      ∀ᶠ i in F, x < centerlaw18M (b i) (f i) := by
    filter_upwards [hv,peakpin18_lower hc hx hb] with i H he
    exact he _ H.1 H.2.2.2.1
  have hr (x : ℝ) (hx : splitgain18Threshold c < x) :
      ∀ᶠ i in F, centerlaw18M (b i) (g i) < x := by
    filter_upwards [hv,peakpin18_upper hc hx hb] with i H he
    exact he _ ⟨H.1.trans_le H.2.1,H.2.2.1⟩ H.2.2.2.2
  have ho : ∀ᶠ i in F, centerlaw18M (b i) (f i) ≤ centerlaw18M (b i) (g i) := by
    filter_upwards [hv,centerlaw18_d_pos hb,(tendsto_nhdsWithin_iff.mp hb).2] with i H hd hu
    exact (centerlaw18_mono hu hd).monotone H.2.1
  constructor
  · exact tendsto_order.2 ⟨hl,fun x hx => (ho.and (hr x hx)).mono fun _ h => h.1.trans_lt h.2⟩
  exact tendsto_order.2 ⟨fun x hx => ((hl x hx).and ho).mono fun _ h => h.1.trans_le h.2,hr⟩

end Selection
