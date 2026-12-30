import StripJet
import Mathlib.Analysis.Calculus.ParametricIntegral

/-! Complex differentiability of the lag transform on the whole plane. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
namespace Selection

def stripExp (x t : ℝ) := Real.exp (x*t-t^2/2)

theorem strip_exp_integrable (x : ℝ) :
    IntegrableOn (stripExp x) (Ioi 0) ∧
    IntegrableOn (fun t => t*stripExp x t) (Ioi 0) := by
  have hp := (gaussianPDFReal_pos 0 1 x one_ne_zero).ne'
  have he (t : ℝ) : stripExp x t = (gaussianPDFReal 0 1 x)⁻¹ * stripD x t := by
    rw [← strip_pdf_exp,inv_mul_cancel_left₀ hp]
    rfl
  constructor
  · rw [show stripExp x = _ from funext he]
    exact (strip_mass x).1.const_mul _
  · have h : (fun t => t*stripExp x t) =
        fun t => (gaussianPDFReal 0 1 x)⁻¹ * (t*stripD x t) := by
      funext t
      rw [he,mul_left_comm]
    rw [h]
    exact (strip_first x).1.const_mul _

theorem stripKernel_norm (w : ℂ) (t : ℝ) : ‖stripKernel w t‖ = stripExp w.re t := by
  rw [strip_kernel_exp,norm_mul,ring_unit,one_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _)]
  rfl

theorem stripKernel_cont (w : ℂ) : Continuous (stripKernel w) := by
  unfold stripKernel
  fun_prop

theorem stripKernel_deriv (z : ℂ) (t : ℝ) :
    HasDerivAt (fun w => stripKernel w t) ((t:ℂ)*stripKernel z t) z := by
  convert ((((hasDerivAt_id' z).mul_const (t:ℂ)).sub_const ((t:ℂ)^2/2))).cexp using 1
  unfold stripKernel
  ring

theorem stripJet_deriv (z : ℂ) : HasDerivAt stripJet (stripJetOne z) z := by
  have hi : IntegrableOn (stripKernel z) (Ioi 0) := by
    exact (strip_exp_integrable z.re).1.mono' (stripKernel_cont _).aestronglyMeasurable
      (ae_of_all _ fun t => (stripKernel_norm z t).le)
  have hc : Continuous (fun t : ℝ => (t:ℂ)*stripKernel z t) :=
    Complex.continuous_ofReal.mul (stripKernel_cont _)
  have hd (t : ℝ) (ht : t ∈ Ioi (0:ℝ)) (w : ℂ) (hw : w ∈ Metric.ball z 1) :
      ‖(t:ℂ)*stripKernel w t‖ ≤ t * stripExp (z.re+1) t := by
    have h : (w-z).re ≤ ‖w-z‖ :=
      (le_abs_self _).trans (Complex.abs_re_le_abs _)
    rw [Complex.sub_re] at h
    rw [Metric.mem_ball,dist_eq_norm] at hw
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ht,stripKernel_norm]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (sub_le_sub
      (mul_le_mul_of_nonneg_right (by linarith : w.re ≤ z.re+1) (le_of_lt ht)) le_rfl)) (le_of_lt ht)
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := stripKernel) (F' := fun w t => (t:ℂ)*stripKernel w t)
    (bound := fun t => t*stripExp (z.re+1) t) (x₀ := z)
    (μ := volume.restrict (Ioi (0:ℝ))) (ε := 1) zero_lt_one
    (Eventually.of_forall fun _ => (stripKernel_cont _).aestronglyMeasurable) hi
    hc.aestronglyMeasurable ((ae_restrict_mem measurableSet_Ioi).mono hd)
    (strip_exp_integrable (z.re+1)).2
    (ae_of_all _ fun t w _ => stripKernel_deriv w t)).2

theorem stripJet_diff : Differentiable ℂ stripJet :=
  fun z => (stripJet_deriv z).differentiableAt

theorem stripJetOne_diff : Differentiable ℂ stripJetOne := by
  have he : stripJetOne = deriv stripJet := funext fun z => (stripJet_deriv z).deriv.symm
  rw [he]
  exact fun z => (stripJet_diff.analyticAt z).fderiv.differentiableAt.clm_apply
    (differentiableAt_const (1:ℂ))

end Selection
