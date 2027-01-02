import Run18PhaseAbsAngle
import Run18PhaseVarResult

/-! For any C¹ weight, the angular correction is absolutely integrable across the whole row even at the singular endpoint. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

variable {F G W g : ℝ → ℝ} {a b x z : ℝ} {upper : Bool}
open MeasureTheory

theorem phaseabs18_mul (he : EqOn W F (Ioo 0 1)) (hc : ContinuousOn W (Icc 0 1))
    (hg : Continuous g) (hi : IntervalIntegrable G volume 0 1) :
    IntervalIntegrable (fun t => g (F t) * G t) volume 0 1 := by
  have hv : ContinuousOn (fun t => g (W t)) (uIcc 0 1) := by
    rw [uIcc_of_le zero_le_one]
    exact hg.comp_continuousOn hc
  have ht := hi.continuousOn_mul hv
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one] at ht ⊢
  refine ht.congr_fun ?_ measurableSet_Ioo
  intro t h
  exact congrArg (fun x => g x * G t) (he h)

theorem phaseabs18_weight (ha : 1 < α) (hk : 0 < k) (hl : 0 < l) (hm : 0 < m)
    (lo : log k < h) (hi : h < log ((k:ℝ)+l+m)) (hg : ContDiff ℝ 1 g) :
    IntervalIntegrable (fun t => deriv g (orbit11Track k l m α h t) *
      deriv (orbit11Track k l m α h) t * phasearc18Theta (phasechart18F k l m α h) t)
      volume 0 1 := by
  obtain ⟨W,he,_,_,hc⟩ := phasevar18_extend ha hk hl hm lo hi
  have hf := phasechart18_interior ha hk hl hm lo hi
  exact phaseabs18_angle (fun t ht => (hf t ht).continuousAt.continuousWithinAt)
    (fun t ht => (phaselog18_deriv (hf t ht)).continuousAt.continuousWithinAt)
    (phaseabs18_mul he hc (hg.continuous_deriv le_rfl) (phasevar18_integrable ha hk hl hm lo hi))

end Selection
