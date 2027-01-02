import Run18TailCostCharge

/-! The inverse-tail cancellation is exactly the derivative of the
centered binary contribution, including all normalization factors. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {ι : Type*} {F : Filter ι} {b : ι → ℝ} {u h x t y : ℝ}

theorem tailcost18_binary_d (hy : 0 < y) (hx : centerlaw18R u * y < 1) :
    HasDerivAt (fun t => quant18W (centerlaw18R u*t) / centerlaw18R u)
      (quant18X (centerlaw18K u + -log y)) y := by
  have hr := centerlaw18_radius u
  have hd := (quant18_w_d ⟨mul_pos hr hy,hx⟩).comp y ((hasDerivAt_id' y).const_mul
    (centerlaw18R u))
  rw [tailcost18_log u hy,mul_one] at hd
  simpa only [mul_div_cancel_right₀ _ hr.ne',Function.comp_def] using hd.div_const (centerlaw18R u)

theorem tailcost18_deriv (hu : 0 < u) (hy : 0 < y) (hx : centerlaw18R u * y < 1) :
    HasDerivAt (tailcost18U u) (tailtay18T u (-log y)) y :=
  ((tailcost18_binary_d hy hx).sub
    ((tailcost18_charge_d hu hy).const_mul (centererr18R u))).const_mul _

theorem tailcost18_j_deriv (hu : 0 < u) (hy : 0 < y) (hx : centerlaw18R u * y < 1) :
    HasDerivAt (tailcost18J u) (tailtay18T u (-log y) - (log y)^2 * tailtay18C) y := by
  rw [mul_comm _ tailtay18C]
  exact (tailcost18_deriv hu hy hx).sub ((shiftpair18_deriv hy).const_mul _)

end Selection
