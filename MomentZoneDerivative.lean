import TiltLimit
import MomentZoneReference

/-! The actual first two score moments are integrals against the shifted
reverse hazard. A common translate dominates both derivative kernels. -/
noncomputable section
open Real Filter MeasureTheory
namespace Selection

theorem momentZone_omegaL (t : ℝ) :
    gaussianOmega t * millsL t ≤ gaussianOmega (t-1) := by
  have h := long_omega_tangent t (t-1)
  rw [(gaussianOmega_deriv _).deriv] at h
  unfold millsL
  linarith only [h,gaussianOmega_pos t]

theorem momentZone_omegaQ (t : ℝ) :
    gaussianOmega t * millsQ t ≤ 4 * gaussianOmega (t-1) := by
  have hz : gaussianOmega 0 < 1 := by
    have h := millsV_pos 0
    unfold millsV millsL at h
    nlinarith
  apply (mul_le_mul_of_nonneg_left (sub_le_self ((millsL t)^2)
    (millsV_pos t).le) (gaussianOmega_pos t).le).trans
  rcases le_total t 0 with ht|ht
  · have hl := millsL_strict.monotone ht
    have hl' : (millsL t)^2 ≤ 1 := by
      have h0 : millsL 0 < 1 := by simpa only [millsL,zero_add] using hz
      nlinarith [millsL_pos t]
    linarith only [mul_le_of_le_one_right (gaussianOmega_pos t).le hl',
      gaussianOmega_strictAnti.antitone (show t-1 ≤ t by linarith),gaussianOmega_pos t]
  have ha : millsL t ≤ 2 * exp ((t-1/2)/2) := by
    unfold millsL
    linarith only [gaussianOmega_strictAnti.antitone ht,hz,add_one_le_exp ((t-1/2)/2)]
  have hq := pow_le_pow_left₀ (millsL_pos t).le ha 2
  rw [mul_pow,← Real.exp_nat_mul,show (2:ℕ) * ((t-1/2)/2) = t-1/2 by norm_num; ring] at hq
  have he := tilt_ratio_eq t (-1)
  rw [show t+ -1 = t-1 by ring,show -(t*(-1))-(-1:ℝ)^2/2 = t-1/2 by ring] at he
  have hphi := (one_le_div (gaussianPhi_pos (t-1))).mpr
    (gaussianPhi_mono (show t-1 ≤ t by linarith))
  have hratio : exp (t-1/2) ≤ gaussianOmega (t-1) / gaussianOmega t := by
    rw [he]
    exact le_mul_of_one_le_right (exp_pos _).le hphi
  linarith only [mul_le_mul_of_nonneg_left hq (gaussianOmega_pos t).le,
    (le_div_iff₀ (gaussianOmega_pos t)).mp hratio]

def MomentZoneKernel (K : ℝ → ℝ) : Prop :=
  Measurable K ∧ (∀ t, 0 < K t) ∧ ∀ y, Integrable (fun t => K t * gaussianOmega (t-y))

def momentZoneJ (K : ℝ → ℝ) (y : ℝ) := ∫ t, K t * gaussianOmega (t-y)

variable {K : ℝ → ℝ}

theorem momentZone_shift (hk : MomentZoneKernel K) {f g : ℝ → ℝ}
    (hi : ∀ y, Integrable (fun t => K t * f (t-y)))
    (hd : ∀ t, HasDerivAt f (-(gaussianOmega t * g t)) t) (hc : Continuous g)
    (hb : ∀ t, 0 < g t) (hu : ∀ t, gaussianOmega t * g t ≤ 4*gaussianOmega (t-1))
    (y : ℝ) :
    Integrable (fun t => K t * (gaussianOmega (t-y) * g (t-y))) ∧
      HasDerivAt (fun z => ∫ t, K t * f (t-z))
        (∫ t, K t * (gaussianOmega (t-y) * g (t-y))) y := by
  have hw : Continuous gaussianOmega :=
    continuous_iff_continuousAt.mpr fun t => (gaussianOmega_deriv t).continuousAt
  apply hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun z t => K t * f (t-z)) (F' := fun z t => K t * (gaussianOmega (t-z) * g (t-z)))
    (bound := fun t => 4*(K t*gaussianOmega (t-(y+2)))) (x₀ := y) (μ := volume) (ε := 1)
    zero_lt_one (Eventually.of_forall fun z => (hi z).aestronglyMeasurable) (hi y)
    (hk.1.mul ((hw.mul hc).measurable.comp (measurable_id.sub measurable_const))).aestronglyMeasurable
    _ ((hk.2.2 (y+2)).const_mul 4)
  · refine ae_of_all _ fun t z _ => ?_
    simpa only [Function.comp_def,neg_mul_neg,mul_one] using
      ((hd (t-z)).comp z ((hasDerivAt_id' z).const_sub t)).const_mul (K t)
  · refine ae_of_all _ fun t z hz => ?_
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hz
    rw [Real.norm_eq_abs,abs_of_pos (mul_pos (hk.2.1 t)
      (mul_pos (gaussianOmega_pos _) (hb _)))]
    dsimp only
    rw [mul_left_comm (4:ℝ)]
    apply mul_le_mul_of_nonneg_left _ (hk.2.1 t).le
    exact (hu _).trans (mul_le_mul_of_nonneg_left
      (gaussianOmega_strictAnti.antitone (by linarith [hz.2])) (by norm_num))

theorem momentZone_first (hk : MomentZoneKernel K) (y : ℝ) :
    Integrable (fun t => K t * (gaussianOmega (t-y) * millsL (t-y))) ∧
    HasDerivAt (momentZoneJ K) (∫ t, K t * (gaussianOmega (t-y) * millsL (t-y))) y := by
  apply momentZone_shift hk hk.2.2 _
    (continuous_iff_continuousAt.mpr fun t => (millsL_deriv t).continuousAt) millsL_pos
  · intro t
    linarith only [momentZone_omegaL t,gaussianOmega_pos (t-1)]
  intro t
  convert gaussianOmega_deriv t using 1
  unfold millsL
  ring

theorem momentZone_second (hk : MomentZoneKernel K) (y : ℝ) :
    Integrable (fun t => K t * (gaussianOmega (t-y) * millsQ (t-y))) ∧
    HasDerivAt (deriv (momentZoneJ K)) (∫ t, K t * (gaussianOmega (t-y) * millsQ (t-y))) y := by
  have he : deriv (momentZoneJ K) = fun z => ∫ t, K t * (gaussianOmega (t-z)*millsL (t-z)) :=
    funext fun z => (momentZone_first hk z).2.deriv
  rw [he]
  refine momentZone_shift hk (f := fun t => gaussianOmega t * millsL t)
    (fun z => (momentZone_first hk z).1) ?_ ?_ millsQ_pos momentZone_omegaQ _
  · intro t
    convert (gaussianOmega_deriv t).mul (millsL_deriv t) using 1
    unfold millsQ millsL
    ring
  have hL : Continuous millsL :=
    continuous_iff_continuousAt.mpr fun t => (millsL_deriv t).continuousAt
  have hV : Continuous millsV :=
    continuous_iff_continuousAt.mpr fun t => (millsV_deriv t).continuousAt
  exact (hL.pow 2).sub hV

end Selection
