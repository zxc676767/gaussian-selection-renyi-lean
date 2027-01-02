import Run18TailCostDerivative
import Run18TailCostContinuity

/-! Compare with the limiting cost directly by Cauchy's mean value
theorem, starting at the zero endpoint. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {ι : Type*} {F : Filter ι} {b : ι → ℝ} {u h x t y : ℝ}

theorem tailcost18_mem {x y : ℝ} (hx : centerlaw18R u*x < 1) (hy : y ≤ x) :
    centerlaw18R u*y < 1 :=
  (mul_le_mul_of_nonneg_left hy (centerlaw18_radius _).le).trans_lt hx

theorem tailcost18_nonneg (hy : 0 ≤ y) : 0 ≤ shiftpair18F y := by
  unfold shiftpair18F
  positivity

theorem tailcost18_compare (hu : 0 < u) (hy : 0 < y) (hx : centerlaw18R u*y < 1) :
    ∃ t ∈ Ioo (0:ℝ) y,
      shiftpair18F y * |tailtay18T u (-log t)| = |tailcost18U u y| * (log t)^2 := by
  obtain ⟨t,ht,he⟩ := exists_ratio_hasDerivAt_eq_ratio_slope
    (tailcost18U u) (fun z => tailtay18T u (-log z)) hy (tailcost18_cont hu hx)
    (fun z hz => tailcost18_deriv hu hz.1 (tailcost18_mem hx hz.2.le))
    shiftpair18F (fun z => (log z)^2) shiftpair18_continuous.continuousOn
    (fun z hz => shiftpair18_deriv hz.1)
  rw [shiftpair18_zero,tailcost18_zero hu,sub_zero,sub_zero] at he
  refine ⟨t,ht,?_⟩
  have h := congrArg (fun a : ℝ => |a|) he
  simpa only [abs_mul,abs_of_nonneg (tailcost18_nonneg hy.le),
    abs_of_nonneg (sq_nonneg (log t))] using h

end Selection
