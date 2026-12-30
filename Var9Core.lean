import Var9Raw
import Var9Cost

noncomputable section
open Set Real MeasureTheory Filter
open scoped Topology
namespace Selection

def var9Path (μ : Measure ℝ) (a : ℝ → ℝ) :=
  var9Cost (var9Moment μ a millsL) (var9Moment μ a millsQ) (var9Moment μ a wr9R)

theorem var9_path_diff {μ : Measure ℝ} [IsProbabilityMeasure μ] {a : ℝ → ℝ}
    (ha : Continuous a) (hn : ∀ t, 0 ≤ a t) (hi : Integrable a μ)
    (il : Integrable millsL μ) (iq : Integrable millsQ μ) (ir : Integrable wr9R μ)
    (hl : Integrable (fun t => millsL t*a t) μ)
    (hq : Integrable (fun t => millsQ t*a t) μ)
    (hr : Integrable (fun t => wr9R t*a t) μ)
    {m q r : ℝ} (hm : 0 < m) (he : ∫ t, millsL t ∂μ = m)
    (hg : ∫ t, millsQ t ∂μ = q) (hv : ∫ t, wr9R t ∂μ = r) (l : ℝ) :
    ContinuousAt (var9Moment μ a millsL) 0 ∧ HasDerivAt (var9Path μ a l)
      (-(∫ t, osc9Variation m q (osc9D m q r) l t * a t ∂μ)) 0 := by
  have cq : Continuous millsQ := continuous_iff_continuousAt.mpr fun t => (millsQ_deriv t).continuousAt
  have cr : Continuous wr9R := continuous_iff_continuousAt.mpr fun t => (wr9_R_diff t).continuousAt
  have dl := var9_n_diff ha hn hi wr9_lcont il hl
  have dq := var9_n_diff ha hn hi cq iq hq
  have dr := var9_n_diff ha hn hi cr ir hr
  rw [he] at dl
  rw [hg] at dq
  rw [hv] at dr
  rw [var9_integrate hi hl hq hr]
  exact ⟨dl.continuousAt,var9_cost_deriv hm ((var9_at_zero _ _ _).trans he)
    ((var9_at_zero _ _ _).trans hg) dl dq dr l⟩

end Selection
