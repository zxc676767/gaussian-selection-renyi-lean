import Run18LabelBlockImage

/-! A product of three binomial coefficients counts distinct labellings, including zero-sized classes. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

open Finset
variable {x y z : ℝ} {upper : Bool}

theorem labelblock18_result (B : Orbit11Block n k l m) (hz : 0 < z)
    (hy : z < y) (hx : y < x) :
    (labelblock18Orbit (B.vector x y z)).card = labelblock18Ways n k l m := by
  classical
  rw [labelblock18_image B hz hy hx,card_image_of_injOn (labelblock18_inj hz hy hx n k l m),
    labelblock18_card]

end Selection
