import Reg8Hazard
import ShortMoment

/-! The third derivative exists as an absolutely convergent integral,
with an exponential moment inequality for its centred integrand. -/
noncomputable section
open Real Filter MeasureTheory
namespace Selection

theorem reg8R_deriv (t : ℝ) : HasDerivAt (fun z => gaussianOmega z * millsQ z)
    (-(gaussianOmega t*reg8R t)) t := by
  convert (gaussianOmega_deriv t).mul (((millsL_deriv t).pow 2).sub (millsV_deriv t))
    using 1
  unfold reg8R millsQ millsL
  ring

theorem reg8R_continuous : Continuous reg8R := by
  have hw : Continuous gaussianOmega :=
    continuous_iff_continuousAt.mpr fun t => (gaussianOmega_deriv t).continuousAt
  have hL : Continuous millsL :=
    continuous_iff_continuousAt.mpr fun t => (millsL_deriv t).continuousAt
  have hV : Continuous millsV :=
    continuous_iff_continuousAt.mpr fun t => (millsV_deriv t).continuousAt
  exact ((hL.pow 3).sub (((continuous_const (y := (3:ℝ))).mul hL).mul hV)).add (hw.mul ((hL.pow 2).sub hV))

theorem reg8_third {K : ℝ → ℝ} (hk : MomentZoneKernel K) (y : ℝ) :
    Integrable (fun t => K t * (gaussianOmega (t-y) * reg8R (t-y))) ∧
    HasDerivAt (deriv (deriv (momentZoneJ K)))
      (∫ t, K t * (gaussianOmega (t-y) * reg8R (t-y))) y := by
  have he : deriv (deriv (momentZoneJ K)) =
      fun z => ∫ t, K t * (gaussianOmega (t-z)*millsQ (t-z)) :=
    funext fun z => (momentZone_second hk z).2.deriv
  rw [he]
  have hw : Continuous gaussianOmega :=
    continuous_iff_continuousAt.mpr fun t => (gaussianOmega_deriv t).continuousAt
  apply hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun z t => K t * (gaussianOmega (t-z) * millsQ (t-z)))
    (F' := fun z t => K t * (gaussianOmega (t-z) * reg8R (t-z)))
    (bound := fun t => 8*(K t*gaussianOmega (t-(y+2)))) (x₀ := y) (μ := volume) (ε := 1)
    zero_lt_one (Eventually.of_forall fun z => (momentZone_second hk z).1.aestronglyMeasurable)
    (momentZone_second hk y).1
    (hk.1.mul ((hw.mul reg8R_continuous).measurable.comp
      (measurable_id.sub measurable_const))).aestronglyMeasurable
    _ ((hk.2.2 (y+2)).const_mul 8)
  · refine ae_of_all _ fun t z _ => ?_
    simpa only [Function.comp_def,neg_mul_neg,mul_one] using
      ((reg8R_deriv (t-z)).comp z ((hasDerivAt_id' z).const_sub t)).const_mul (K t)
  · refine ae_of_all _ fun t z hz => ?_
    rw [Metric.mem_ball,Real.dist_eq,abs_lt] at hz
    rw [Real.norm_eq_abs,abs_mul,abs_of_pos (hk.2.1 t)]
    dsimp only
    rw [mul_left_comm (8:ℝ)]
    apply mul_le_mul_of_nonneg_left _ (hk.2.1 t).le
    exact (reg8_dom _).trans (mul_le_mul_of_nonneg_left
      (gaussianOmega_strictAnti.antitone (by linarith [hz.2])) (by norm_num))

variable {n : ℕ} {p : Fin n → ℝ}

theorem reg8_tangent (hp : Law p) (v : Fin n → ℝ) (x : ℝ) :
    gaussianJ p v (-x+1) ≤ exp (gaussianM p v x)*gaussianJ p v (-x) := by
  obtain ⟨z,hz,he⟩ := exists_hasDerivAt_eq_slope (logGap (gaussianJ p v)) (gaussianM p v)
    (show x-1 < x by linarith)
    (fun t _ => (gaussianLogGap_deriv hp v t).continuousAt.continuousWithinAt)
    (fun t _ => gaussianLogGap_deriv hp v t)
  unfold logGap at he
  rw [show x-(x-1) = 1 by ring,div_one,show -(x-1) = -x+1 by ring,
    log_div (gaussianJ_pos hp v _).ne' (gaussianJ_pos hp v _).ne',
    log_div (gaussianJ_pos hp v _).ne' (gaussianJ_pos hp v _).ne'] at he
  rw [← log_le_log_iff (gaussianJ_pos hp v _) (mul_pos (exp_pos _) (gaussianJ_pos hp v _)),
    log_mul (exp_pos _).ne' (gaussianJ_pos hp v _).ne',log_exp]
  linarith only [he,gaussianM_increasing hp v hz.2]

end Selection

