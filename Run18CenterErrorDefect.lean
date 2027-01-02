import Run18QuantileLawSlope
import Run18CenterLawBase

/-! Subtract the entropy multiplier at the moving center and
differentiate in the inverse-tail variable, keeping the order fixed. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {ι : Type*} {F : Filter ι} {b : ι → ℝ} {u : ℝ}

def centererr18R (u : ℝ) :=
  quant18X (centerlaw18K u) / (1 - exp (-(u*centerlaw18K u)))

def centererr18D (u k : ℝ) := quant18X k - centererr18R u * (1-exp (-(u*k)))

def centererr18V (u k : ℝ) := quant18Slope k - u*centererr18R u * exp (-(u*k))

def centererr18W (u k : ℝ) := quant18Curve k + u^2*centererr18R u * exp (-(u*k))

theorem centererr18_value (hu : 0 < u) (hk : 0 < centerlaw18K u) :
    centererr18D u (centerlaw18K u) = 0 := by
  have hh : 0 < 1-exp (-(u*centerlaw18K u)) :=
    sub_pos.mpr (exp_lt_one_iff.mpr (neg_neg_of_pos (mul_pos hu hk)))
  rw [centererr18D,centererr18R,div_mul_cancel₀ _ hh.ne',sub_self]

theorem centererr18_d (u : ℝ) {k : ℝ} (hk : 0 < k) :
    HasDerivAt (centererr18D u) (centererr18V u k) k := by
  have he := ((hasDerivAt_id' k).const_mul u).neg.exp
  have ht := (quant18_x_d hk).sub ((he.const_sub 1).const_mul (centererr18R u))
  convert ht using 1
  unfold centererr18V
  ring

theorem centererr18_dd (u : ℝ) {k : ℝ} (hk : 0 < k) :
    HasDerivAt (centererr18V u) (centererr18W u k) k := by
  have he := ((hasDerivAt_id' k).const_mul u).neg.exp
  have ht := (quant18_slope_d hk).sub (he.const_mul (u*centererr18R u))
  convert ht using 1
  unfold centererr18W
  ring

end Selection
