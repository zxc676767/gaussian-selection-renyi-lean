import Run18CenterErrorDefect

/-! An exact identity for the slope of the centered derivative.
All divisions are justified at positive order and center. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {ι : Type*} {F : Filter ι} {b : ι → ℝ} {u : ℝ}

theorem centererr18_price (hu : 0 < u) (hk : 0 < centerlaw18K u) :
    centererr18R u * exp (-(u*centerlaw18K u)) =
      quant18X (centerlaw18K u) / (exp (u*centerlaw18K u)-1) := by
  have h : 0 < exp (u*centerlaw18K u) - 1 :=
    sub_pos.mpr (one_lt_exp_iff.mpr (mul_pos hu hk))
  have hh : 0 < 1-exp (-(u*centerlaw18K u)) :=
    sub_pos.mpr (exp_lt_one_iff.mpr (neg_neg_of_pos (mul_pos hu hk)))
  rw [centererr18R,div_mul_eq_mul_div,div_eq_div_iff hh.ne' h.ne',exp_neg]
  field_simp

theorem centererr18_pair (hu : 0 < u) (hk : 0 < centerlaw18K u) :
    centererr18V u (centerlaw18K u) =
      quant18Slope (centerlaw18K u) *
        (exp (u*centerlaw18K u) - 1 -
          u*(quant18X (centerlaw18K u) * (quant18H (centerlaw18K u) / √2))) /
        (exp (u*centerlaw18K u)-1) := by
  have h : 0 < exp (u*centerlaw18K u) - 1 :=
    sub_pos.mpr (one_lt_exp_iff.mpr (mul_pos hu hk))
  have hh := quant18_positive (centerlaw18K u)
  rw [centererr18V, mul_assoc u,centererr18_price hu hk,quant18Slope]
  field_simp
  ring

end Selection
