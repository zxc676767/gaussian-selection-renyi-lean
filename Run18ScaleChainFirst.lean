import Run18ScaleLimitResult
import Run18ScaleMixResult

/-! Differentiate the chart and the first radial correction before extending at the endpoint. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

variable {p q : ℝ → ℝ} {L t : ℝ}

theorem scalechain18_first (hp : ScaleSmooth18 p) (ht : t < 1) :
    HasDerivAt (fun x => p (orbit11Lift x)) (scalelimit18D p (orbit11Lift t)) t :=
  (hp.reg (orbit11Lift t)).differentiableAt.hasDerivAt.comp t (scalelimit18_lift ht)

theorem scalechain18_second (hp : ScaleSmooth18 p) (ht : t < 1) :
    HasDerivAt (fun x => scalelimit18D p (orbit11Lift x))
      (scalelimit18DD p (orbit11Lift t)) t := by
  have hl := scalelimit18_lift ht
  have hf := (phaselog18_deriv (hp.reg (orbit11Lift t))).differentiableAt.hasDerivAt.comp t hl
  have h := hf.mul ((hl.const_add 1).pow 2)
  unfold scalelimit18D scalelimit18DD
  convert h using 1
  simp only [Function.comp_apply]
  ring

end Selection
