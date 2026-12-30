import Osc9Density
import Osc9Domain
noncomputable section
open Real Set MeasureTheory Filter
open scoped ENNReal Topology
namespace Selection

theorem osc9_domain (x : ℝ) {p : ℝ → ℝ} (hp : Monotone p)
    [IsProbabilityMeasure (osc9Measure x p)] :
    Osc9Domain (osc9Measure x p) {t | 0 < p t} := by
  let w : ℝ → ℝ≥0∞ := fun t => (osc9Density x p t).toNNReal
  have hw : Measurable w := by
    have hc : Continuous gaussianOmega := continuous_iff_continuousAt.mpr
      fun t => (gaussianOmega_deriv t).continuousAt
    have hz : Continuous gaussianPhi := continuous_iff_continuousAt.mpr
      fun t => (gaussianPhi_deriv t).continuousAt
    have hd : Measurable (osc9Density x p) :=
      (hc.mul (hz.comp (continuous_id.sub continuous_const))).measurable.mul hp.measurable
    exact hd.real_toNNReal.coe_nnreal_ennreal
  have he (t : ℝ) : w t ≠ 0 ↔ 0 < p t := by
    have h := mul_pos (gaussianOmega_pos t) (gaussianPhi_pos (t-x))
    simp only [w,Ne,ENNReal.coe_eq_zero,Real.toNNReal_eq_zero,not_le,osc9Density,
      mul_pos_iff_of_pos_left h]
  have ha : ∀ᵐ t ∂osc9Measure x p, 0 < p t :=
    (ae_withDensity_iff hw).mpr (Eventually.of_forall (fun t => (he t).mp))
  refine ⟨ha,?_,?_⟩
  · intro t ht U hU
    obtain ⟨δ,hδ,hd⟩ := Metric.mem_nhds_iff.mp hU
    apply pos_iff_ne_zero.mpr
    intro h0
    have hs : Ioo t (t+δ) ⊆ {u | w u ≠ 0} ∩ U := by
      intro u hu
      refine ⟨(he u).mpr (lt_of_lt_of_le ht (hp hu.1.le)),hd ?_⟩
      rw [Metric.mem_ball,Real.dist_eq,abs_of_pos (sub_pos.mpr hu.1)]
      linarith only [hu.2]
    have hzero := measure_mono_null hs ((withDensity_apply_eq_zero hw).mp h0)
    exact (not_lt_of_ge hzero.le) (isOpen_Ioo.measure_pos volume
      (nonempty_Ioo.mpr (lt_add_of_pos_right t hδ)))
  intro t
  obtain ⟨y,hy⟩ := ha.exists
  exact ⟨max t y,hy.trans_le (hp (le_max_right _ _)),le_max_left _ _⟩

end Selection
