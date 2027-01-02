import Run18RootPathResult
import Run18PhaseMomentResult

/-! The derivative of the actual objective track vanishes at each stationary angle, even when the angular zero is degenerate. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

variable {F g W : ℝ → ℝ} {a x : ℝ} {upper : Bool}
open MeasureTheory

theorem phaseremove18_critical (ha : 1 < α) (hl : 0 < l)
    (R : Orbit11Root k l m α h u) :
    HasDerivAt (orbit11Track k l m α h) 0 u := by
  have hk := R.shape.left
  letI : NeZero (k+l+m) := ⟨by omega⟩
  let B := Orbit11Block.canon (le_refl (k+l+m))
  apply (rootpath18_result B ha hl R).congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds R.shape.middle R.shape.bound] with x hx
  have S : Orbit11Shape k l m x := ⟨hk,R.shape.right,hx.1,hx.2⟩
  rw [orbit11Track,if_neg R.shape.right.ne',orbit11_direct_eq S ha R.lo R.hi]
  exact (orbit11_arc_feasible S ha R.lo R.hi (le_refl (k+l+m))).2.2.symm

theorem phaseremove18_jump (hw : AnalyticAt ℝ W a) (hd : HasDerivAt W 0 a)
    (hg : ContDiff ℝ 1 g) (F : ℝ → ℝ) :
    Tendsto (fun x => deriv g (W x) * deriv W x * phasearc18Theta F x) (𝓝 a) (𝓝 0) := by
  have ht : Tendsto (fun x => deriv g (W x) * deriv W x) (𝓝 a) (𝓝 0) := by
    have hv : ContinuousAt (fun x => deriv g (W x) * deriv W x) a :=
      ((hg.continuous_deriv le_rfl).continuousAt.comp hw.continuousAt).mul
        (phaselog18_deriv hw).continuousAt
    simpa only [hd.deriv,mul_zero] using hv.tendsto
  apply ht.zero_mul_isBoundedUnder_le
  refine ⟨1/2, eventually_map.mpr (Eventually.of_forall fun x => ?_)⟩
  change ‖phasearc18Theta F x‖ ≤ 1/2
  rw [Real.norm_eq_abs]
  exact (abs_lt.mpr (phasearc18_bounds F x)).le

end Selection
