import Run18RateQuantResult
import Run18TailCostError
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-! The first correction has primitive y minus y log y. The error is totalized at zero to keep all statements meaningful for vanishing coordinates. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {ι : Type*} {F : Filter ι} {b : ι → ℝ} {u h x t y m s : ℝ}

variable {n : ℕ} {p : Fin (n+1) → ℝ} {j : Fin (n+1)}

variable {r g f : ι → ℝ} {N : ι → ℕ}

variable {a ε : ℝ} {l : ℕ}

def ratecost18P (y : ℝ) := y - y * log y

def ratecost18E (u y : ℝ) :=
  tailcost18J u y / ratescale18R u - ratequant18A * ratecost18P y

def ratecost18D (u x : ℝ) :=
  (tailtay18T u x - x^2 * tailtay18C) / ratescale18R u - ratequant18A * x

theorem ratecost18_cont : Continuous ratecost18P :=
  continuous_id.sub Real.continuous_mul_log

theorem ratecost18_zero : ratecost18P 0 = 0 := by simp [ratecost18P]

theorem ratecost18_d (hy : 0 < y) : HasDerivAt ratecost18P (-log y) y := by
  convert (hasDerivAt_id' y).sub ((hasDerivAt_id' y).mul (Real.hasDerivAt_log hy.ne')) using 1
  field_simp

theorem ratecost18_error_d (hu : 0 < u) (hy : 0 < y) (hx : centerlaw18R u * y < 1) :
    HasDerivAt (ratecost18E u) (ratecost18D u (-log y)) y := by
  rw [ratecost18D,neg_sq]
  exact ((tailcost18_j_deriv hu hy hx).div_const (ratescale18R u)).sub
    ((ratecost18_d hy).const_mul ratequant18A)

theorem ratecost18_error_cont (hu : 0 < u) (hx : centerlaw18R u * x < 1) :
    ContinuousOn (ratecost18E u) (Icc 0 x) :=
  ((tailcost18_j_cont hu hx).div_const _).sub
    (continuousOn_const.mul ratecost18_cont.continuousOn)

end Selection
