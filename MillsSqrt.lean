import NormalLogTail
import MillsConclusion
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! The square root of minus log Φ is strictly convex.
The derivative of the curvature numerator is negative. Its lower
bound tends to zero at the right endpoint. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

def lossCurvature (x : ℝ) :=
  -2 * normalLoss x * deriv gaussianOmega x - (gaussianOmega x)^2

theorem lossCurvature_deriv (x : ℝ) :
    HasDerivAt lossCurvature
      (-2 * normalLoss x * deriv (deriv gaussianOmega) x) x := by
  have hω := (gaussianOmega_deriv x).differentiableAt.hasDerivAt
  have hd := (gaussianOmega_second x).differentiableAt.hasDerivAt
  convert (((normalLoss_deriv x).const_mul (-2)).mul hd).sub (hω.pow 2) using 1
  norm_num

theorem lossCurvature_strict : StrictAnti lossCurvature := by
  apply strictAnti_of_deriv_neg
  intro x
  rw [(lossCurvature_deriv x).deriv]
  exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by norm_num) (normalLoss_pos x))
    (gaussianOmega_second_pos x)

theorem gaussianOmega_tendsto : Tendsto gaussianOmega atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    tendsto_inv_atTop_zero (Eventually.of_forall fun x => (gaussianOmega_pos x).le) ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
  rw [← one_div,le_div_iff₀ hx]
  have hv := millsV_pos x
  unfold millsV millsL at hv
  nlinarith [sq_nonneg (gaussianOmega x)]

theorem lossCurvature_pos (x : ℝ) : 0 < lossCurvature x := by
  have hl : Tendsto (fun t => -(gaussianOmega t)^2) atTop (𝓝 0) := by
    simpa using (gaussianOmega_tendsto.pow 2).neg
  have hb : 0 ≤ lossCurvature (x+1) := by
    apply le_of_tendsto hl
    filter_upwards [eventually_ge_atTop (x+1)] with t ht
    apply le_trans _ (lossCurvature_strict.antitone ht)
    have hm := mul_neg_of_pos_of_neg (normalLoss_pos t) (gaussianOmega_deriv_range t).2
    unfold lossCurvature
    linarith
  exact hb.trans_lt (lossCurvature_strict (by linarith))

theorem sqrtLoss_deriv (x : ℝ) :
    HasDerivAt (fun t => √(normalLoss t)) (-gaussianOmega x / (2 * √(normalLoss x))) x :=
  (normalLoss_deriv x).sqrt (normalLoss_pos x).ne'

theorem sqrtLoss_second_pos (x : ℝ) :
    0 < deriv (deriv (fun t => √(normalLoss t))) x := by
  have hx : 0 < √(normalLoss x) := Real.sqrt_pos.mpr (normalLoss_pos x)
  have hn : 2 * √(normalLoss x) ≠ 0 := (mul_pos (by norm_num : (0:ℝ)<2) hx).ne'
  have hω := (gaussianOmega_deriv x).differentiableAt.hasDerivAt
  have hd : deriv (fun t => √(normalLoss t)) =
      (fun t => -gaussianOmega t / (2 * √(normalLoss t))) :=
    funext fun t => (sqrtLoss_deriv t).deriv
  rw [hd, (hω.neg.div ((sqrtLoss_deriv x).const_mul 2) hn).deriv]
  apply div_pos _ (sq_pos_of_ne_zero hn)
  have he : -deriv gaussianOmega x * (2 * √(normalLoss x)) -
      -gaussianOmega x * (2 * (-gaussianOmega x / (2 * √(normalLoss x)))) =
      lossCurvature x / √(normalLoss x) := by
    unfold lossCurvature
    field_simp
    nlinarith [congrArg (fun t => t * deriv gaussianOmega x)
      (Real.sq_sqrt (normalLoss_pos x).le)]
  rw [he]
  exact div_pos (lossCurvature_pos x) hx

theorem normalLoss_sqrt_strictConvex :
    StrictConvexOn ℝ Set.univ (fun x => √(normalLoss x)) := by
  apply strictConvexOn_of_deriv2_pos convex_univ
    (fun x _ => (sqrtLoss_deriv x).continuousAt.continuousWithinAt)
  exact fun x _ => sqrtLoss_second_pos x

end Selection
