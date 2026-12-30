import GridRows1
import GridRows2
import GridRows3
import GridLift

/-! The concrete staircase used in the four-label comparison. -/
noncomputable section
namespace Selection

def gridRate : ℝ → ℝ :=
  (gridLift (gridLift (gridLift (gridLift (gridLift (gridLift (gridLift (gridLift (gridLift (gridLift (gridLift (gridLift (gridLift (gridLift (gridLift (gridLift (gridLift (gridLift (gridLift (gridLift (gridLift (fun _ => 3)
    (-2/1) (3389/1000))
    (-7/4) (3409/1000))
    (-3/2) (3431/1000))
    (-5/4) (1727/500))
    (-1/1) (1739/500))
    (-3/4) (3503/1000))
    (-1/2) (3529/1000))
    (-1/4) (711/200))
    (0/1) (3581/1000))
    (1/4) (1803/500))
    (1/2) (363/100))
    (3/4) (913/250))
    (1/1) (459/125))
    (5/4) (369/100))
    (3/2) (741/200))
    (7/4) (1859/500))
    (2/1) (3729/1000))
    (9/4) (1869/500))
    (5/2) (749/200))
    (11/4) (3751/1000))
    (3/1) (751/200))

theorem gridRate_valid : MomentZoneRate gridRate :=
  (gridLift_rate (gridLift_rate (gridLift_rate (gridLift_rate (gridLift_rate (gridLift_rate (gridLift_rate (gridLift_rate (gridLift_rate (gridLift_rate (gridLift_rate (gridLift_rate (gridLift_rate (gridLift_rate (gridLift_rate (gridLift_rate (gridLift_rate (gridLift_rate (gridLift_rate (gridLift_rate (gridLift_rate gridRate_three
    grid_step_00)
    grid_step_01)
    grid_step_02)
    grid_step_03)
    grid_step_04)
    grid_step_05)
    grid_step_06)
    grid_step_07)
    grid_step_08)
    grid_step_09)
    grid_step_10)
    grid_step_11)
    grid_step_12)
    grid_step_13)
    grid_step_14)
    grid_step_15)
    grid_step_16)
    grid_step_17)
    grid_step_18)
    grid_step_19)
    grid_step_20)

theorem gridRate_ratio {n : ℕ} {p v : Fin n → ℝ} {z : ℝ}
    (henv : ∀ t, tiltEnv t * gaussianOmega t ≤
      deriv (fun x => Real.log (gaussianK p v (z+x))) t) :
    Monotone (fun t => gaussianK p v (z+t) / momentZoneG gridRate t) :=
  momentZone_ratio gridRate_valid henv

end Selection
