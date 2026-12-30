import MillsSigns

/-! The survival integral of the reverse Gaussian hazard.
For fixed x, the derivative of ω(t) - ℓ(x)H(t) is strictly negative
to the right of x. We need only H(t) → 0, not a Mills expansion. -/
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology
namespace Selection

def normalLoss (x : ℝ) := -log (gaussianPhi x)

theorem normalLoss_pos (x : ℝ) : 0 < normalLoss x :=
  neg_pos.mpr (log_neg (gaussianPhi_pos x) (gaussianPhi_lt_one x))

theorem normalLoss_deriv (x : ℝ) : HasDerivAt normalLoss (-gaussianOmega x) x :=
  ((gaussianPhi_deriv x).log (gaussianPhi_pos x).ne').neg

theorem normalLoss_tendsto : Tendsto normalLoss atTop (𝓝 0) := by
  have he : (⋃ t : ℝ, Iio t) = univ := by
    apply eq_univ_of_forall
    intro x
    exact mem_iUnion.mpr ⟨x+1,show x < x+1 by linarith⟩
  have hl := tendsto_measure_iUnion_atTop (μ := gaussianReal 0 1) (s := fun t : ℝ => Iio t)
    (fun _ _ h => Iio_subset_Iio h)
  rw [he, measure_univ] at hl
  have hf : Tendsto gaussianPhi atTop (𝓝 1) := by
    simpa [gaussianPhi, Function.comp_def] using
      (ENNReal.tendsto_toReal ENNReal.one_ne_top).comp hl
  simpa only [normalLoss, log_one, neg_zero] using (hf.log one_ne_zero).neg

theorem mills_loss_strict (x : ℝ) : millsL x * normalLoss x < gaussianOmega x := by
  let g := fun t => gaussianOmega t - millsL x * normalLoss t
  have hl : StrictMono millsL :=
    strictMono_of_deriv_pos fun t => by rw [(millsL_deriv t).deriv]; exact millsV_pos t
  have hd (t : ℝ) : HasDerivAt g ((millsL x - millsL t)*gaussianOmega t) t := by
    convert (gaussianOmega_deriv t).sub ((normalLoss_deriv t).const_mul (millsL x)) using 1
    unfold millsL
    ring
  have hg : StrictAntiOn g (Ici x) := by
    apply strictAntiOn_of_deriv_neg (convex_Ici _) (fun t _ => (hd t).continuousAt.continuousWithinAt)
    intro t ht
    rw [interior_Ici, mem_Ioi] at ht
    rw [(hd t).deriv]
    exact mul_neg_of_neg_of_pos (sub_neg.mpr (hl ht)) (gaussianOmega_pos t)
  have hxy : x < x + 1 := by linarith
  have hv : 0 ≤ g (x+1) := by
    have hb : Tendsto (fun t => -(millsL x * normalLoss t)) atTop (𝓝 0) := by
      simpa only [mul_zero,neg_zero] using (normalLoss_tendsto.const_mul (millsL x)).neg
    apply le_of_tendsto hb
    filter_upwards [eventually_ge_atTop (x+1)] with t ht
    apply le_trans _ (hg.antitoneOn (mem_Ici.mpr hxy.le) (mem_Ici.mpr (hxy.le.trans ht)) ht)
    dsimp [g]
    linarith [gaussianOmega_pos t]
  exact sub_pos.mp (hv.trans_lt (hg (mem_Ici.mpr le_rfl) (mem_Ici.mpr hxy.le) hxy))


theorem normalLoss_log_deriv (x : ℝ) :
    HasDerivAt (fun t => log (normalLoss t)) (-gaussianOmega x / normalLoss x) x :=
  (normalLoss_deriv x).log (normalLoss_pos x).ne'

theorem normalLoss_log_strictConcave :
    StrictConcaveOn ℝ univ (fun x => log (normalLoss x)) := by
  apply strictConcaveOn_of_deriv2_neg (convex_univ) (fun x _ =>
    (normalLoss_log_deriv x).continuousAt.continuousWithinAt)
  intro x _
  change deriv (deriv (fun t => log (normalLoss t))) x < 0
  have he : deriv (fun t => log (normalLoss t)) =
      (fun t => -gaussianOmega t / normalLoss t) :=
    funext fun t => (normalLoss_log_deriv t).deriv
  rw [he, ((gaussianOmega_deriv x).neg.div (normalLoss_deriv x) (normalLoss_pos x).ne').deriv]
  apply div_neg_of_neg_of_pos _ (pow_pos (normalLoss_pos x) _)
  have h := mul_lt_mul_of_pos_right (mills_loss_strict x) (gaussianOmega_pos x)
  unfold millsL at h
  linarith

end Selection
