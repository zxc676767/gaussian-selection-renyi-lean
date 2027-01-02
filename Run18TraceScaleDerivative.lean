import Run18TraceChargeDerivative
import Run18TailCostDerivative

/-! Differentiate the smooth upper approximation, retaining the leader correction exactly. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {ι : Type*} {F : Filter ι} {b : ι → ℝ} {u h x t y m s : ℝ}

variable {n : ℕ} {p : Fin (n+1) → ℝ} {j : Fin (n+1)}

variable {r g f : ι → ℝ} {N : ι → ℕ}

variable {a ε : ℝ} {l : ℕ}

def trscale18E (n : ℕ) (u y : ℝ) :=
  tailcurve18D u * (1-tracech18L n u y ^ u)

def trscale18R (n : ℕ) (u y : ℝ) :=
  tailtay18T u (-log y) + trscale18E n u y

theorem trscale18_d [NeZero n] (hu : 0 < u) (hy : y ∈ tailcurve18Range n u) :
    HasDerivAt (tailcurve18U n u) (trscale18R n u y) y := by
  have hh := (tailcurve18_strict hy).trans_le (tracech18_small hy)
  have hd := ((tailcost18_binary_d hy.1 hh).const_mul (tailcurve18K u)).sub
    ((tracech18_d hu hy).const_mul (tailcurve18D u))
  convert hd using 1
  unfold trscale18R trscale18E tailtay18T centererr18D tracech18G tailcurve18D tailcurve18K
  rw [←tailcost18_power u hy.1,Real.mul_rpow (centerlaw18_radius u).le hy.1.le]
  ring

end Selection
