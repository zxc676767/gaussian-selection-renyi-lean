import TiltIntegral
import TiltRatio

noncomputable section
open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
namespace Selection

theorem tiltR_mass {r : ℝ} (hr : 1 ≤ r) :
    (∫ t, tiltD (tiltR r) 0 t) = 1/r := by
  have h0 : 0 < r := by linarith
  have hd (t : ℝ) : HasDerivAt (tiltR r) (r*tiltD (tiltR r) 0 t) t := by
    rw [tiltD,add_zero,mul_left_comm]
    exact tiltR_deriv _ _
  have hb : Tendsto (tiltR r) atBot (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds triad_Phi_bot
      (fun t => (tiltR_pos r t).le) (tiltR_bound hr)
  have ht : Tendsto (tiltR r) atTop (𝓝 1) := by
    have hh : ContinuousAt (fun u : ℝ => exp (r*Real.log u)) 1 :=
      Real.continuous_exp.continuousAt.comp (continuousAt_const.mul (Real.continuousAt_log one_ne_zero))
    simpa only [Function.comp_def,log_one,mul_zero,exp_zero] using hh.tendsto.comp triad_Phi_top
  have h := integral_of_hasDerivAt_of_tendsto hd
    ((tiltD_int (tiltR_cont r) (tiltR_pos r) (tiltR_bound hr) (le_refl 0)).const_mul r) hb ht
  rw [integral_mul_left,sub_zero,mul_comm] at h
  exact (eq_div_iff h0.ne').mpr h

theorem tiltR_int {r x : ℝ} (hr : 1 ≤ r) (hx : 0 ≤ x) :
    Integrable (fun t => tiltD (tiltR r) x t * (r*gaussianOmega t)) := by
  have h0 : 0 < r := by linarith
  have hc : Continuous gaussianOmega :=
    continuous_iff_continuousAt.mpr fun t => (gaussianOmega_deriv t).continuousAt
  refine ((scoreMajorant_integrable 0).const_mul r).mono'
    ((tiltD_cont (tiltR_cont r) x).mul (continuous_const.mul hc)).aestronglyMeasurable ?_
  filter_upwards with t
  have hp : 0 < tiltD (tiltR r) x t := mul_pos (tiltR_pos _ _) (gaussianOmega_pos _)
  rw [Real.norm_eq_abs,abs_of_pos (mul_pos hp (mul_pos h0 (gaussianOmega_pos _))),mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ h0.le
  have h := scoreMajorant_bound 0 0 t le_rfl
  rw [add_zero,← gaussianPhi_mul_omega] at h
  exact le_trans (mul_le_mul_of_nonneg_right
    (mul_le_mul (tiltR_bound hr t) (gaussianOmega_strictAnti.antitone
      (by linarith : t ≤ t+x)) (gaussianOmega_pos _).le (gaussianPhi_pos t).le)
    (gaussianOmega_pos t).le) h

theorem tiltD_positive {K : ℝ → ℝ} (hc : Continuous K) (hk : ∀ t, 0 < K t)
    (hu : ∀ t, K t ≤ gaussianPhi t) {x : ℝ} (hx : 0 ≤ x) : 0 < ∫ t, tiltD K x t :=
  integral_pos_of_integrable_nonneg_nonzero (x := 0) (tiltD_cont hc x)
    (tiltD_int hc hk hu hx) (fun t => (mul_pos (hk t) (gaussianOmega_pos _)).le)
    (mul_pos (hk 0) (gaussianOmega_pos _)).ne'

end Selection
