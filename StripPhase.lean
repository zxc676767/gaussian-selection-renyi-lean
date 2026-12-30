import StripVariance
import RingCos

/-! A centered Fourier estimate for the normal lag. -/
noncomputable section
open Real MeasureTheory Set
namespace Selection

def stripWave (f : ℝ → ℝ) (s m t : ℝ) := ringTrace (s*(t-m)) * (f t : ℂ)

theorem stripWave_norm (f : ℝ → ℝ) (s m t : ℝ) : ‖stripWave f s m t‖ = |f t| := by
  rw [stripWave,norm_mul,ring_unit,one_mul]
  simp

theorem stripWave_int {f : ℝ → ℝ} (hf : IntegrableOn f (Ioi 0)) (hc : Continuous f)
    (s m : ℝ) : IntegrableOn (stripWave f s m) (Ioi 0) := by
  have ht : Continuous (stripWave f s m) := by
    unfold stripWave ringTrace
    fun_prop
  exact hf.norm.mono' ht.aestronglyMeasurable (Filter.Eventually.of_forall fun t =>
    (stripWave_norm f s m t).le)

theorem stripWave_bound {f : ℝ → ℝ} (hf : ∀ t ∈ Ioi (0:ℝ), 0 ≤ f t) (s m : ℝ) :
    ‖∫ t in Ioi (0:ℝ), stripWave f s m t‖ ≤ ∫ t in Ioi (0:ℝ), f t := by
  refine (norm_integral_le_integral_norm _).trans_eq ?_
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t ht
  dsimp only
  rw [stripWave_norm,abs_of_nonneg (hf t ht)]

theorem stripWave_shift (f : ℝ → ℝ) (s m : ℝ) :
    ‖∫ t in Ioi (0:ℝ), stripWave f s m t‖ = ‖∫ t in Ioi (0:ℝ), stripWave f s 0 t‖ := by
  have he : stripWave f s m = fun t => ringTrace (-(s*m))*stripWave f s 0 t := by
    funext t
    rw [stripWave,stripWave,← mul_assoc,sub_zero]
    unfold ringTrace
    rw [← Complex.exp_add]
    congr 2
    push_cast
    ring
  rw [he,integral_mul_left,norm_mul,ring_unit,one_mul]

theorem stripD_cont (x : ℝ) : Continuous (stripD x) :=
  continuous_iff_continuousAt.mpr fun t => (stripD_deriv x t).continuousAt

theorem stripWave_lower (x s m : ℝ) :
    gaussianPhi x - s^2/2 * (∫ t in Ioi (0:ℝ), (t-m)^2*stripD x t) ≤
      ‖∫ t in Ioi (0:ℝ), stripWave (stripD x) s 0 t‖ := by
  have hi := stripWave_int (strip_mass x).1 (stripD_cont x) s m
  rw [← stripWave_shift _ _ m]
  have hr (z : ℂ) : RCLike.re z ≤ ‖z‖ :=
    (le_abs_self z.re).trans (Complex.abs_re_le_abs z)
  refine le_trans ?_ (hr _)
  rw [← integral_re hi,← (strip_mass x).2,← integral_mul_left,
    ← integral_sub (strip_mass x).1 ((strip_variance x m).1.const_mul _)]
  refine integral_mono ((strip_mass x).1.sub ((strip_variance x m).1.const_mul _)) ?_ ?_
  · exact Complex.reCLM.integrable_comp hi
  intro t
  change stripD x t - s^2/2*((t-m)^2*stripD x t) ≤ (stripWave (stripD x) s m t).re
  rw [stripWave,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero,
    ringTrace,Complex.exp_ofReal_mul_I_re]
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right
    (one_sub_sq_div_two_le_cos (x := s*(t-m))) (stripD_pos x t).le)
  ring

theorem stripWave_fifth (x : ℝ) {s : ℝ} (hs : |s| ≤ 5/4) :
    gaussianPhi x / 5 ≤ ‖∫ t in Ioi (0:ℝ), stripWave (stripD x) s 0 t‖ := by
  have hh := stripWave_lower x s (millsL x)
  rw [strip_centered] at hh
  have hv : millsV x ≤ 1 := sub_le_self _ (mul_nonneg (millsL_pos _).le (gaussianOmega_pos _).le)
  have hs' : s^2/2 * millsV x ≤ 4/5 := by
    have hp := mul_le_mul_of_nonneg_left hv (by positivity : 0 ≤ s^2/2)
    linarith [sq_le_sq' (abs_le.mp hs).1 (abs_le.mp hs).2]
  exact le_trans (by nlinarith [mul_le_mul_of_nonneg_right hs' (gaussianPhi_pos x).le]) hh

end Selection
