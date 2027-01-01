import Gauss15Integral
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

noncomputable section
open Set MeasureTheory Complex Filter
open scoped Topology
namespace Selection

/-- Integrating a continuous logarithmic derivative fixes a branch
by its value at the starting point of the path. -/
theorem gauss15_lift {F G : ℝ → ℂ} {c : ℂ} (hc : exp c = F 0)
    (hg : Continuous G) (hf : ∀ t ∈ Icc (0:ℝ) 1, HasDerivAt F (F t*G t) t) :
    exp (c + ∫ t in (0:ℝ)..1, G t) = F 1 := by
  let H := fun x => c + ∫ t in (0:ℝ)..x, G t
  have h (t : ℝ) : HasDerivAt H (G t) t :=
    (intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable 0 t)
      hg.stronglyMeasurable.stronglyMeasurableAtFilter hg.continuousAt).const_add c
  have H' (t : ℝ) (ht : t ∈ uIcc (0:ℝ) 1) :
      HasDerivAt (fun s => exp (-H s) * F s) (0:ℂ) t := by
    rw [uIcc_of_le zero_le_one] at ht
    convert (h t).neg.cexp.mul (hf t ht) using 1
    ring
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt H'
    (intervalIntegrable_const (μ := volume))
  have he' : exp (-(H 1))*F 1 = exp (-(H 0))*F 0 := by
    rw [intervalIntegral.integral_zero] at he
    exact sub_eq_zero.mp he.symm
  have hr : exp (-H 0)*F 0 = 1 := by
    simp only [H,intervalIntegral.integral_same,add_zero,←hc,←exp_add,neg_add_cancel,exp_zero]
  rw [hr,exp_neg,inv_mul_eq_one₀ (exp_ne_zero _)] at he'
  exact he'

theorem gauss15_log_deriv {L P : ℂ → ℂ} {z v : ℂ} (hc : ContinuousAt L z)
    (he : ∀ᶠ w in 𝓝 z, exp (L w) = P w) (hp : HasDerivAt P v z) :
    HasDerivAt L (v/P z) z := by
  have h0 := he.self_of_nhds
  have hn : P z ≠ 0 := h0 ▸ exp_ne_zero (L z)
  have h1 : P z/P z ∈ slitPlane := by rw [div_self hn]; exact one_mem_slitPlane
  have hd := ((hp.div_const (P z)).clog h1).const_add (L z)
  rw [div_self hn,div_one] at hd
  refine hd.congr_of_eventuallyEq ?_
  have hv : ∀ᶠ w in 𝓝 z, (L w-L z).im ∈ Ioo (-Real.pi) Real.pi :=
    (continuous_im.continuousAt.comp (hc.sub continuousAt_const)).eventually
      (Ioo_mem_nhds (by simp [Real.pi_pos]) (by simp [Real.pi_pos]))
  filter_upwards [he,hv] with w hw ht
  change L w = L z + log (P w/P z)
  rw [←hw,←h0,←exp_sub,log_exp ht.1 ht.2.le]
  ring

end Selection