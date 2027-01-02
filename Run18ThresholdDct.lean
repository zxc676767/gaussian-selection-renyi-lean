import Run18ThresholdBase

/-! The limiting single-label probability and continuity of the reduced profile. -/
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology
namespace Selection


theorem threshold18_limit (j m : ℕ) (d : ℝ) :
    Tendsto (winning18B j m d) atTop (𝓝 (threshold18W j d)) := by
  apply tendsto_integral_filter_of_dominated_convergence
    (F := fun x => threshold18F j m d x) (f := threshold18F j 0 d 0) (gaussianPDFReal 0 1)
    (Eventually.of_forall fun x => (threshold18_int _ _ _ _).aestronglyMeasurable)
    (Eventually.of_forall fun x => ae_of_all _ (threshold18_bound j m d x))
    (integrable_gaussianPDFReal _ _)
  filter_upwards with t
  have ht : Tendsto (fun x : ℝ => t-d+x) atTop atTop := by
    refine tendsto_atTop.mpr (fun r => ?_)
    filter_upwards [eventually_ge_atTop (r-(t-d))] with x hx
    linarith only [hx]
  have hl := triad_Phi_top.comp ht
  simpa only [threshold18F,pow_zero,one_pow,Function.comp_def] using
    ((hl.pow m).const_mul (gaussianPhi (t-d)^j)).const_mul (gaussianPDFReal 0 1 t)

theorem threshold18_continuous (j : ℕ) : Continuous (threshold18W j) := by
  apply continuous_iff_continuousAt.mpr
  intro d
  apply tendsto_integral_filter_of_dominated_convergence
    (F := fun x => threshold18F j 0 x 0) (f := threshold18F j 0 d 0) (gaussianPDFReal 0 1)
    (Eventually.of_forall fun x => (threshold18_int _ _ _ _).aestronglyMeasurable)
    (Eventually.of_forall fun x => ae_of_all _ (threshold18_bound j 0 x 0))
    (integrable_gaussianPDFReal _ _)
  filter_upwards with t
  have h := threshold18_phi
  have hc : Continuous (fun x => threshold18F j 0 x 0 t) := by
    unfold threshold18F
    fun_prop
  exact hc.tendsto _

theorem threshold18_atTop {j : ℕ} (hj : 0 < j) :
    Tendsto (threshold18W j) atTop (𝓝 0) := by
  have hz : (0:ℝ) = ∫ _ : ℝ, (0:ℝ) := by simp
  rw [hz]
  apply tendsto_integral_filter_of_dominated_convergence
    (F := fun x => threshold18F j 0 x 0) (f := fun _ => (0:ℝ)) (gaussianPDFReal 0 1)
    (Eventually.of_forall fun x => (threshold18_int _ _ _ _).aestronglyMeasurable)
    (Eventually.of_forall fun x => ae_of_all _ (threshold18_bound j 0 x 0))
    (integrable_gaussianPDFReal _ _)
  filter_upwards with t
  have ht : Tendsto (fun x : ℝ => t-x) atTop atBot := by
    refine tendsto_atBot.mpr (fun r => ?_)
    filter_upwards [eventually_ge_atTop (t-r)] with x hx
    linarith only [hx]
  have hl := triad_Phi_bot.comp ht
  simpa only [threshold18F,pow_zero,mul_one,Function.comp_def,sub_eq_add_neg,
    zero_pow hj.ne',mul_zero] using (hl.pow j).const_mul (gaussianPDFReal 0 1 t)

end Selection
