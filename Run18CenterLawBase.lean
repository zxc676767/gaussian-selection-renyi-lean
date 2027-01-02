import Run18HorizonSlope
import Run18HorizonRoot

/-! The moving normalization of Theorem 29. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {ι : Type*} {F : Filter ι} {b f g : ι → ℝ} {m u h : ℝ}

def centerlaw18K (u : ℝ) :=
  horizon18Z/u-(log (4*π*horizon18Z/u)-1)/(2*horizon18Z-1)

def centerlaw18R (u : ℝ) := exp (-centerlaw18K u)

def centerlaw18D (u : ℝ) := 1+u-centerlaw18R u ^ u

def centerlaw18M (u h : ℝ) :=
  (1-exp (-(u*h)))/(centerlaw18D u*centerlaw18R u)

def centerlaw18L := 1-exp (-horizon18Z)

theorem centerlaw18_z : 0 < horizon18Z := zero_lt_one.trans horizon18_root.1

theorem centerlaw18_pos : 0 < centerlaw18L :=
  sub_pos.mpr (exp_lt_one_iff.mpr (neg_neg_of_pos centerlaw18_z))

theorem centerlaw18_radius (u : ℝ) : 0 < centerlaw18R u := exp_pos _

theorem centerlaw18_power (u : ℝ) :
    centerlaw18R u ^ u = exp (-(u*centerlaw18K u)) := by
  rw [Real.rpow_def_of_pos (centerlaw18_radius u),centerlaw18R,log_exp,neg_mul,mul_comm]

end Selection
