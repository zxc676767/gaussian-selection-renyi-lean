import Run18CenterErrorPrice

/-! Rewrite the entropy part of the rescaled second derivative using
only quantities that have finite, nonzero limits at the center. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {ι : Type*} {F : Filter ι} {b : ι → ℝ} {u : ℝ}

theorem centererr18_tilt (hu : 0 < u) (hk : 0 < centerlaw18K u) (t : ℝ) :
    (√(centerlaw18K u))^3 * (u^2*centererr18R u * exp (-(u*t))) =
      (u*centerlaw18K u)^2 * (quant18X (centerlaw18K u) / √(centerlaw18K u)) /
        (exp (u*centerlaw18K u)-1) * exp (u*centerlaw18K u - u*t) := by
  have hh : 0 < √(centerlaw18K u) := sqrt_pos.mpr hk
  have he : exp (-(u*t)) =
      exp (-(u*centerlaw18K u)) * exp (u*centerlaw18K u-u*t) := by
    rw [←exp_add]
    congr 1
    ring
  have hs : (√(centerlaw18K u))^3 = (centerlaw18K u)^2 / √(centerlaw18K u) := by
    apply (eq_div_iff hh.ne').mpr
    rw [←pow_succ,show (3:ℕ)+1 = 2*2 by decide,pow_mul,sq_sqrt hk.le]
  rw [he,hs,mul_assoc (u^2),←mul_assoc (centererr18R u),
    centererr18_price hu hk]
  ring

end Selection
