import Run18PhaseRowCongr
import Run18PhaseSumTrace

/-! On the open arc the derivative of the composed weight gives the product in the trace formula. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

variable {F g : ℝ → ℝ} {a b c x : ℝ}

variable {W w G : ℝ → ℝ}

def phasemoment18Weight (F w g : ℝ → ℝ) (x : ℝ) :=
  g (w x) * phasearc18R F x - deriv g (w x) * deriv w x * phasearc18Theta F x

theorem phasemoment18_kernel (he : EqOn G F (Ioo 0 1))
    (hw : EqOn W w (Ioo 0 1)) (ha : AnalyticOnNhd ℝ W (Ioo 0 1))
    (hg : ContDiff ℝ 1 g) :
    EqOn (phasecell18Weight G (g ∘ W)) (phasemoment18Weight F w g) (Ioo 0 1) := by
  intro t ht
  have h : G =ᶠ[𝓝 t] F := by
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with x hx
    exact he hx
  have hv : W =ᶠ[𝓝 t] w := by
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with x hx
    exact hw hx
  have hd := ((hg.differentiable le_rfl (W t)).hasDerivAt.comp t
    (ha t ht).differentiableAt.hasDerivAt).deriv
  rw [phasecell18Weight,phasemoment18Weight,Function.comp_apply,hd,phaserow18_kernel he ht,
    phasearc18Theta,phasearc18Theta,h.deriv_eq,h.eq_of_nhds,hv.deriv_eq,hv.eq_of_nhds]

end Selection
