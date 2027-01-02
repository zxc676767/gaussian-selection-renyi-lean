import Run18PhaseRowCongr
import Run18PhaseCapLayer

/-! The corrected superlevel sets use only interior values of the original residual. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

variable {F g : ℝ → ℝ} {a b c x : ℝ}

variable {G : ℝ → ℝ}

theorem phaseall18_tail (he : EqOn G F (Ioo 0 1)) :
    EqOn (phasecap18Tail G) (phasecap18Tail F) (Ioo 0 1) := by
  intro t ht
  have h : G =ᶠ[𝓝 t] F := by
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with y hy
    exact he hy
  rw [phasecap18Tail,phasecap18Tail,phaserow18_tail he ⟨ht.1.le,ht.2⟩,
    phasearc18Start,phasearc18Start,phasearc18Theta,phasearc18Theta,h.deriv_eq,h.eq_of_nhds]

theorem phaseall18_layer (he : EqOn G F (Ioo 0 1)) (x : ℝ) :
    orbit11Length (fun v => x < phasecap18Tail G v) =
      orbit11Length (fun v => x < phasecap18Tail F v) := by
  apply orbit11_length_congr
  intro v hv
  rw [phaseall18_tail he hv]

end Selection
