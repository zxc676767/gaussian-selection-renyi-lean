import Run18TailCostBase

/-! The power charge differentiates to the exponential correction
on the inverse-tail scale. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {ι : Type*} {F : Filter ι} {b : ι → ℝ} {u h x t y : ℝ}

theorem tailcost18_log (u : ℝ) (hy : 0 < y) :
    -log (centerlaw18R u*y) = centerlaw18K u + -log y := by
  rw [log_mul (centerlaw18_radius u).ne' hy.ne',centerlaw18R,log_exp,neg_add,neg_neg]

theorem tailcost18_power (u : ℝ) (hy : 0 < y) :
    (centerlaw18R u)^u * y^u = exp (-(u*(centerlaw18K u + -log y))) := by
  rw [←Real.mul_rpow (centerlaw18_radius u).le hy.le,←tailcost18_log u hy,
    Real.rpow_def_of_pos (mul_pos (centerlaw18_radius u) hy)]
  congr 1
  ring

theorem tailcost18_charge_d (hu : 0 < u) (hy : 0 < y) :
    HasDerivAt (fun t => tailcost18C u t/(1+u))
      (1-exp (-(u*(centerlaw18K u + -log y)))) y := by
  have hd := Real.hasDerivAt_rpow_const (x:=y) (p:=1+u) (Or.inl hy.ne')
  rw [show 1+u-1=u by ring] at hd
  have h := (((hasDerivAt_id' y).const_mul (1+u)).sub
    (hd.const_mul ((centerlaw18R u)^u))).div_const (1+u)
  convert h using 1
  rw [←tailcost18_power u hy]
  field_simp
  ring

end Selection
