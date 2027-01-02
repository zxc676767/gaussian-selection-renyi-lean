import Run18TraceBinary
import Run18MixChain
import Run18BinaryGap
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-! The Shannon trace has constant normalized curvature equal to one. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection


theorem trace18_shannon : Trace18 negMulLog := by
  have h (x : ℝ) : deriv (deriv negMulLog) x = -x⁻¹ := deriv2_negMulLog x
  refine ⟨negMulLog_zero,negMulLog_one,continuous_negMulLog.continuousOn,
    fun _ hx => (hasDerivAt_negMulLog hx.1.ne').differentiableAt,?_,?_,?_⟩
  · intro x hx
    apply differentiableAt_of_deriv_ne_zero
    rw [h]
    exact neg_ne_zero.mpr (inv_ne_zero hx.1.ne')
  · intro x hx
    rw [h]
    exact neg_neg_of_pos (inv_pos.mpr hx.1)
  intro x hx y hy _
  simp [h,hx.1.ne',hy.1.ne']

theorem trace18_H (n : ℕ) (p : Fin n → ℝ) : trace18S negMulLog p = mix18H p := by
  simp [trace18S,Real.negMulLog_eq_neg,mix18H]

theorem trace18_B (u : ℝ) : trace18B negMulLog u = bin18H u := by
  simp only [trace18B,Real.negMulLog_eq_neg,bin18H,sub_eq_add_neg]

theorem trace18_level : trace18Level negMulLog 2 = log 2 := by
  rw [← (trace18_boundary trace18_shannon).2,trace18_B]
  unfold bin18H
  rw [show (1:ℝ)-1/2=1/2 by norm_num,one_div,log_inv]
  ring

end Selection
