import Run18PhaseInversePos
import Run18PhaseVarLeft

/-! A bounded continuous factor with bounded inverse relates absolute convergence of the phase to that of Z'. The singular endpoint has measure zero. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

variable {F G W g : ℝ → ℝ} {a b x z : ℝ} {upper : Bool}
open MeasureTheory

theorem phaseinverse18_local (ha : 0 < a)
    (hf : ∀ t ∈ Ioo (0:ℝ) a, AnalyticAt ℝ F t) (hd : ∀ t ∈ Ioo (0:ℝ) a, 0 < deriv F t)
    (he : EqOn W (phaseremove18Z F) (Ioo 0 a)) (hc : ContinuousOn W (Icc 0 a)) :
    IntervalIntegrable (phasearc18R F) volume 0 a ↔
      IntervalIntegrable (deriv (phaseremove18Z F)) volume 0 a := by
  let D := fun x => π * (1 + W x ^ 2)
  have hp (x : ℝ) : D x ≠ 0 := by unfold D; positivity
  have hD : ContinuousOn D (uIcc 0 a) := by
    rw [uIcc_of_le ha.le]
    exact continuousOn_const.mul (continuousOn_const.add (hc.pow 2))
  have hE (t : ℝ) (ht : t ∈ Ioo (0:ℝ) a) :
      phasearc18R F t = deriv (phaseremove18Z F) t / D t := by
    rw [phaseremove18_identity (hf t ht) (hd t ht).ne']
    simp only [D,he ht]
  constructor
  · intro h
    have hi := h.mul_continuousOn hD
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le ha.le] at hi ⊢
    refine hi.congr_fun ?_ measurableSet_Ioo
    intro t ht
    exact (eq_div_iff (hp t)).mp (hE t ht)
  intro h
  have hi := h.mul_continuousOn (hD.inv₀ (fun t _ => hp t))
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le ha.le] at hi ⊢
  refine hi.congr_fun ?_ measurableSet_Ioo
  intro t ht
  exact (div_eq_mul_inv _ _).symm.trans (hE t ht).symm

end Selection
