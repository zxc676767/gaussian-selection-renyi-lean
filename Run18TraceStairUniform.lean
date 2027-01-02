import Run18TraceStairProfile
import Run18TraceStairBands
import Run18TailZoneUniform

/-! Combine the simultaneous crossing theorem with the complete local classification of minimizers. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {ι : Type*} {F : Filter ι} {b : ι → ℝ} {u h x t y m s : ℝ}

variable {n : ℕ} {p : Fin (n+1) → ℝ} {j : Fin (n+1)}

variable {r g f : ι → ℝ} {N : ι → ℕ}

variable {a ε : ℝ} {l : ℕ}

theorem trstair18_uniform (n : ℕ) [NeZero n] (he : 0 < ε) {K : Set ℝ}
    (hK : IsCompact K) (hk : ∀ m ∈ K, 0 < m) :
    ∀ᶠ u : ℝ in 𝓝[>] 0, ∃ H : Fin (n-1) → ℝ, trstair18Cuts n ε u K H ∧
      ∀ h, centerlaw18M u h ∈ K → trstair18Profile n u h H := by
  filter_upwards [trstair18_cuts n he hK hk,tailzone18_uniform (n:=n) he hK hk,
    trstair18_domain hK hk] with u hc hv hd
  obtain ⟨H,hw⟩ := hc
  refine ⟨H,hw,?_⟩
  intro h hh
  obtain ⟨ha,hz⟩ := hv h hh
  exact trstair18_profile (hw.2.2 h hh) hw.1 ha (hd h hh) hz

end Selection
