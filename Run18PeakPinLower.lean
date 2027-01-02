import Run18PeakPinBase
import Run18OrderFlatResult

/-! Any split maximizer lies above every prescribed subcritical normalized mass for sufficiently small orders, including nonpositive comparison levels. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {ι : Type*} {F : Filter ι} {b : ι → ℝ} {u h x t y m s : ℝ}

variable {n : ℕ} {p : Fin (n+1) → ℝ} {j : Fin (n+1)}

variable {r g f : ι → ℝ} {N : ι → ℕ}

variable {a ε : ℝ} {l : ℕ}

variable {c : ℕ}

theorem peakpin18_lower (hc : 1 ≤ c) (ht : m < splitgain18Threshold c)
    (hb : Tendsto b F (𝓝[>] 0)) :
    ∀ᶠ i in F, ∀ h > 0, peakpin18Split c (b i) h → m < centerlaw18M (b i) h := by
  obtain ⟨z,hz,he⟩ := exists_between (max_lt ht (peakpin18_positive hc))
  obtain ⟨δ,hp,hd⟩ := ordflat18_result hc ((le_max_right _ _).trans_lt hz) he
  filter_upwards [hb.eventually (Ioc_mem_nhdsGT hp)] with i hi
  rintro h hh ⟨p,ho,H⟩
  apply lt_of_not_ge
  intro hle
  have hl := hle.trans ((le_max_left _ _).trans hz.le)
  exact ordmax18_not H (((hd _ hi).2 _ hh hl).2.2 p ho)

end Selection
