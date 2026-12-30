import ZoneQMass
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-! The derivative of the shifted variance has total mass at most one.
It also controls the second score kernel against any weight bounded by one. -/
noncomputable section
open Filter MeasureTheory Set
namespace Selection

theorem zoneQ_shifted_var (y t : ℝ) :
    HasDerivAt (fun u => millsV (u-y)) (gaussianOmega (t-y)*millsQ (t-y)) t := by
  simpa only [Function.comp_def,mul_one] using
    (millsV_deriv (t-y)).comp t ((hasDerivAt_id' t).sub_const y)

theorem zoneQ_var_integral {G : ℝ → ℝ} (hk : MomentZoneKernel G)
    (hg : ∀ t, G t ≤ 1) (y : ℝ) :
    (∫ t, G t * (gaussianOmega (t-y) * millsQ (t-y))) ≤ 1 := by
  have hi := (momentZone_second hk y).1
  have ht := intervalIntegral_tendsto_integral hi
    (show Tendsto (fun t : ℝ => -t) atTop atBot from tendsto_neg_atTop_atBot) tendsto_id
  apply le_of_tendsto ht
  filter_upwards [eventually_ge_atTop (0:ℝ)] with a ha
  have hw : Continuous gaussianOmega := continuous_iff_continuousAt.mpr fun x =>
    (gaussianOmega_deriv x).continuousAt
  have hl : Continuous millsL := continuous_iff_continuousAt.mpr fun x =>
    (millsL_deriv x).continuousAt
  have hv : Continuous millsV := continuous_iff_continuousAt.mpr fun x =>
    (millsV_deriv x).continuousAt
  have hq : Continuous millsQ := (hl.pow 2).sub hv
  have hj : IntervalIntegrable (fun t => gaussianOmega (t-y)*millsQ (t-y)) volume (-a) a :=
    ((hw.mul hq).comp (continuous_id.sub continuous_const)).intervalIntegrable _ _
  apply (intervalIntegral.integral_mono (neg_le_self ha) hi.intervalIntegrable hj
    (fun t => mul_le_of_le_one_left (mul_pos (gaussianOmega_pos _) (millsQ_pos _)).le (hg t))).trans
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => zoneQ_shifted_var y t) hj]
  exact (sub_le_self _ (millsV_pos _).le).trans (millsV_lt_one _).le

theorem zoneQ_moment_bound {G : ℝ → ℝ} (hk : MomentZoneKernel G)
    (hg : ∀ t, G t ≤ gaussianPhi t) {y : ℝ} (hy : y ≤ 4) :
    (∫ t, 2*(G t * gaussianOmega (t-y)) + G t * (gaussianOmega (t-y)*millsQ (t-y))) ≤ 51 := by
  rw [integral_add ((hk.2.2 y).const_mul 2) (momentZone_second hk y).1,integral_mul_left]
  linarith only [zoneQ_mass hk hg hy,
    zoneQ_var_integral hk (fun t => (hg t).trans (gaussianPhi_le_one t)) y]

end Selection
