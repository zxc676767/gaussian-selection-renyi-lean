import Power10Base

/-! The one-sided drift condition for a truncated Gaussian power profile.
The exponent is any nonnegative real, with no upper bound. -/
noncomputable section
open Real MeasureTheory Set Filter ProbabilityTheory
open scoped Topology
namespace Selection


def power10W (x C k t : ℝ) := C*gaussianOmega t*gaussianPhi (t-x)^k

theorem power10_slope {x C k a : ℝ} (hC : 0 ≤ C) (hk : 0 ≤ k)
    (hc : 1 ≤ millsL a-k*gaussianOmega (a-x)) :
    Power10Slope a (power10W x C k) := by
  refine ⟨fun t => mul_nonneg (mul_nonneg hC (gaussianOmega_pos _).le)
    (Real.rpow_nonneg (gaussianPhi_pos _).le _),
    fun t => millsL t-k*gaussianOmega (t-x),?_,?_⟩
  · intro t
    have he : power10W x C k =
        fun u => C*gaussianOmega u*exp (osc9Z x u*k) := by
      funext u
      rw [power10W,Real.rpow_def_of_pos (gaussianPhi_pos _)]
      rfl
    rw [he]
    convert ((gaussianOmega_deriv t).const_mul C).mul
      (((osc9_zdiff x t).mul_const k).exp) using 1
    unfold millsL
    ring
  intro t ht
  have hw := gaussianOmega_strictAnti.antitone (sub_le_sub_right ht x)
  change 1+(millsL t-millsL a) ≤ millsL t-k*gaussianOmega (t-x)
  linarith only [hc,mul_le_mul_of_nonneg_left hw hk]

theorem power10_floor {x k a : ℝ} (hx : 0 ≤ x) (hk : 1 ≤ k)
    (hc : 1 ≤ millsL a-k*gaussianOmega (a-x)) : 1 ≤ a := by
  have hw := gaussianOmega_strictAnti.antitone (sub_le_self a hx)
  unfold millsL at hc
  linarith only [hc,hw,mul_le_mul_of_nonneg_right hk (gaussianOmega_pos (a-x)).le]

end Selection
