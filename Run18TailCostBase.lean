import Run18TailTaylorScale
import Run18ShiftPairContinuity

/-! One-coordinate entropy charge and centered binary objective.
All are zero at zero mass when the order increment is positive. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {ι : Type*} {F : Filter ι} {b : ι → ℝ} {u h x t y : ℝ}

def tailcost18C (u y : ℝ) :=
  (1+u)*y - (centerlaw18R u)^u * y^(1+u)

def tailcost18U (u y : ℝ) :=
  (√(centerlaw18K u))^3 * (quant18W (centerlaw18R u*y) / centerlaw18R u -
    centererr18R u * (tailcost18C u y / (1+u)))

def tailcost18J (u y : ℝ) := tailcost18U u y - tailtay18C * shiftpair18F y

theorem tailcost18_charge_zero (hu : 0 < u) : tailcost18C u 0 = 0 := by
  simp only [tailcost18C,Real.zero_rpow (by positivity : 1+u ≠ 0),mul_zero,sub_zero]

theorem tailcost18_zero (hu : 0 < u) : tailcost18U u 0 = 0 := by
  simp only [tailcost18U,tailcost18_charge_zero hu,mul_zero,quant18_zero,zero_div,sub_zero]

theorem tailcost18_j_zero (hu : 0 < u) : tailcost18J u 0 = 0 := by
  rw [tailcost18J,tailcost18_zero hu,shiftpair18_zero,mul_zero,sub_zero]

theorem tailcost18_charge_cont (hu : 0 < u) : Continuous (tailcost18C u) :=
  (continuous_const.mul continuous_id').sub
    (continuous_const.mul (Real.continuous_rpow_const (by positivity : 0 ≤ 1+u)))

end Selection
