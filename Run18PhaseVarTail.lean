import Run18PhaseVarLeft

/-! Derivatives computed on the open arc may be integrated using an analytic extension on any regular closed subinterval. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

variable {F G W g : ℝ → ℝ} {a b x z : ℝ} {upper : Bool}
open MeasureTheory

theorem phasevar18_tail (he : EqOn W F (Ioo 0 1)) (ha : 0 ≤ a) (hb : a ≤ 1)
    (hw : AnalyticOnNhd ℝ W (Icc a 1)) :
    IntervalIntegrable (deriv F) volume a 1 := by
  have hc : ContinuousOn (deriv W) (uIcc a 1) := by
    rw [uIcc_of_le hb]
    exact fun t ht => (phaselog18_deriv (hw t ht)).continuousAt.continuousWithinAt
  have hi := hc.intervalIntegrable (μ:=volume)
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hb] at hi ⊢
  refine hi.congr_fun ?_ measurableSet_Ioo
  intro t ht
  have h : W =ᶠ[𝓝 t] F := by
    filter_upwards [Ioo_mem_nhds (ha.trans_lt ht.1) ht.2] with y hy
    exact he hy
  exact h.deriv_eq

end Selection
