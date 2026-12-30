import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Tactic.Linarith

/-! Transfer of a one-sided shift estimate to the logarithmic derivative. -/
noncomputable section
open Filter Real
open scoped Topology
namespace Selection

theorem score_shift_lower {J : ℝ → ℝ} (hJ : Differentiable ℝ J) (hp : ∀ y, 0 < J y)
    (A y : ℝ) (hb : ∀ u : ℝ, 0 ≤ u → J (y-2*u) ≤ Real.exp (u*(y-A)) * J y) :
    (A-y)/2 ≤ deriv J y / J y := by
  have hl : HasDerivAt (fun u => J (y-2*u)) (deriv J y * (-2)) 0 := by
    simpa only [Function.comp_def, mul_zero, sub_zero, mul_one] using
      (hJ (y-2*0)).hasDerivAt.comp 0 (((hasDerivAt_id' (0:ℝ)).const_mul 2).const_sub y)
  have hr : HasDerivAt (fun u => exp (u*(y-A)) * J y) ((y-A)*J y) 0 := by
    simpa only [zero_mul, exp_zero, one_mul] using
      (((hasDerivAt_id' (0:ℝ)).mul_const (y-A)).exp.mul_const (J y))
  have he : deriv J y * (-2) - (y-A)*J y ≤ 0 := by
    apply le_of_tendsto (hl.sub hr).tendsto_slope_zero_right
    filter_upwards [self_mem_nhdsWithin] with u hu
    change 0 < u at hu
    simp only [zero_add, mul_zero, sub_zero, zero_mul, exp_zero, one_mul, sub_self, smul_eq_mul]
    exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hu.le) (sub_nonpos.mpr (hb u hu.le))
  rw [le_div_iff₀ (hp y)]
  linarith

end Selection
