import Run18ScaleChainFirst

/-! Continuity of the second chain rule expression at all finite chart points. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

variable {p q : ℝ → ℝ} {L t : ℝ}

theorem scalechain18_result (hp : ScaleSmooth18 p) (ht : t < 1) :
    ContinuousAt (fun x => scalelimit18DD p (orbit11Lift x)) t := by
  have h := (scalelimit18_lift ht).continuousAt
  have ha := phaselog18_deriv (hp.reg (orbit11Lift t))
  have hd := ha.continuousAt.comp h
  have he := (phaselog18_deriv ha).continuousAt.comp h
  have hb : ContinuousAt (fun x => 1 + orbit11Lift x) t := continuousAt_const.add h
  exact (he.mul (hb.pow 4)).add (continuousAt_const.mul (hd.mul (hb.pow 3)))

end Selection
