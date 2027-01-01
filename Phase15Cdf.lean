import Phase15Integral
import Gauss15Tilt

noncomputable section
open Set Complex Filter MeasureTheory ProbabilityTheory
open scoped Topology
namespace Selection

theorem phase15_cdf_bot (w : ℂ) :
    Tendsto (fun t : ℝ => gauss15Φ ((t:ℂ)-w)) atBot (𝓝 0) := by
  have he : Tendsto (fun t : ℝ => t-w.re) atBot atBot := by
    apply tendsto_atBot.2
    intro a
    filter_upwards [eventually_le_atBot (a+w.re)] with x hx
    linarith
  have h := (triad_Phi_bot.comp he).mul_const (Real.exp ((-w.im)^2/2))
  rw [zero_mul] at h
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
    (fun _ => norm_nonneg _) (fun t => ?_)
  simpa only [Function.comp_def,sub_re,sub_im,ofReal_re,ofReal_im,zero_sub] using
    gauss15_tilt ((t:ℂ)-w)

theorem phase15_cdf_integral (q x : ℝ) (z : ℂ) :
    (∫ t in Iic x, phase15Density q t z) = phase15Cdf q x z := by
  let w := phase15Shift q z
  have hd (s : ℝ) : HasDerivAt (fun t : ℝ => phase15Cdf q t z) (phase15Density q s z) s := by
    have h := (gauss15_cdf _).comp (s:ℂ) ((hasDerivAt_id' (s:ℂ)).sub_const w)
    rw [phase15_density]
    simpa only [Function.comp_def,mul_one,phase15Cdf,w] using
      h.comp_ofReal.const_mul (phase15Bias q z)
  have hl : Tendsto (fun t : ℝ => phase15Cdf q t z) atBot (𝓝 0) := by
    simpa only [phase15Cdf,w,mul_zero] using (phase15_cdf_bot w).const_mul (phase15Bias q z)
  rw [integral_Iic_of_hasDerivAt_of_tendsto' (fun s _ => hd s)
    (phase15_density_int q z).integrableOn hl,sub_zero]

theorem phase15_cdf_good {F : ℂ → ℂ} (h : Phase15Good F) (q x : ℝ) :
    Phase15Good (fun z => phase15Cdf q x z*F z) := by
  have he := phase15_integral (μ := volume.restrict (Iic x))
    (fun t => phase15_density_good h q t)
    (fun z => ((phase15_density_int q z).mul_const (F z)).integrableOn)
  simp only [integral_mul_right,phase15_cdf_integral] at he
  exact he

end Selection