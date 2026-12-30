import NormalRatios
import MillsSqrtMean
import Mathlib.Analysis.Calculus.ParametricIntegral

/-! Differentiate a normal-loss mixture three times. The dominating
functions for all three derivatives require only a first absolute moment. -/
noncomputable section
open MeasureTheory Filter
namespace Selection

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {M : Ω → ℝ}

def mixtureLoss (μ : Measure Ω) (M : Ω → ℝ) (y : ℝ) : ℝ :=
  ∫ x, normalLoss (M x - y) ∂μ

theorem gaussianOmega_second_lt_millsL (t : ℝ) :
    deriv (deriv gaussianOmega) t < millsL t := by
  rw [(gaussianOmega_second t).deriv]
  calc
    _ < gaussianOmega t * (millsL t)^2 :=
      mul_lt_mul_of_pos_left (sub_lt_self _ (millsV_pos t)) (gaussianOmega_pos t)
    _ = (millsL t * gaussianOmega t) * millsL t := by ring
    _ < 1 * millsL t := mul_lt_mul_of_pos_right (sub_pos.mp (millsV_pos t)) (millsL_pos t)
    _ = millsL t := one_mul _

theorem mixture_shift_deriv (hm : Measurable M) (hi : Integrable M μ)
    {f g : ℝ → ℝ} {C : ℝ} (hf : ∀ v, Integrable (fun x => f (M x - v)) μ)
    (hd : ∀ t, HasDerivAt f (-g t) t) (hg : Continuous g)
    (hb : ∀ t, ‖g t‖ ≤ C + 2*|t|) (y : ℝ) :
    Integrable (fun x => g (M x-y)) μ ∧
      HasDerivAt (fun v => ∫ x, f (M x-v) ∂μ) (∫ x, g (M x-y) ∂μ) y := by
  let B := fun x => C + 2 * (|M x - y| + 1)
  have hB : Integrable B μ :=
    (integrable_const C).add ((((hi.sub (integrable_const y)).abs).add
      (integrable_const 1)).const_mul 2)
  apply hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun v x => f (M x-v)) (F' := fun v x => g (M x-v))
    (bound := B) (x₀ := y) (μ := μ) (ε := 1) zero_lt_one
    (Eventually.of_forall fun v => (hf v).aestronglyMeasurable) (hf y)
    (hg.measurable.comp (hm.sub measurable_const)).aestronglyMeasurable _ hB
  · refine ae_of_all _ fun x v _ => ?_
    simpa only [Function.comp_def, neg_mul_neg, mul_one] using
      (hd (M x-v)).comp v ((hasDerivAt_id' v).const_sub (M x))
  · refine ae_of_all _ fun x v hv => ?_
    rw [Metric.mem_ball, Real.dist_eq, abs_sub_comm] at hv
    apply le_trans (hb _)
    dsimp only [B]
    linarith [abs_sub_le (M x) y v]

variable (hm : Measurable M) (hi : Integrable M μ)
  (hl : ∀ y, Integrable (fun x => normalLoss (M x-y)) μ)
  (hb : ∀ t : ℝ, gaussianOmega t ≤ gaussianOmega 0 + |t|)

include hm hi hl hb

theorem mixtureLoss_first (y : ℝ) :
    Integrable (fun x => gaussianOmega (M x-y)) μ ∧
    HasDerivAt (mixtureLoss μ M) (∫ x, gaussianOmega (M x-y) ∂μ) y := by
  refine mixture_shift_deriv hm hi (C := gaussianOmega 0) hl normalLoss_deriv
    (continuous_iff_continuousAt.mpr fun t => (gaussianOmega_deriv t).continuousAt) ?_ y
  intro t
  rw [Real.norm_eq_abs,abs_of_pos (gaussianOmega_pos t)]
  linarith [hb t, abs_nonneg t]

theorem mixtureLoss_deriv (y : ℝ) :
    HasDerivAt (mixtureLoss μ M) (∫ x, gaussianOmega (M x-y) ∂μ) y :=
  (mixtureLoss_first hm hi hl hb y).2

theorem mixtureLoss_second (y : ℝ) :
    Integrable (fun x => -deriv gaussianOmega (M x-y)) μ ∧
    HasDerivAt (deriv (mixtureLoss μ M)) (∫ x, -deriv gaussianOmega (M x-y) ∂μ) y := by
  have he : deriv (mixtureLoss μ M) = fun v => ∫ x, gaussianOmega (M x-v) ∂μ :=
    funext fun v => (mixtureLoss_deriv hm hi hl hb v).deriv
  rw [he]
  refine mixture_shift_deriv hm hi (g := fun t => -deriv gaussianOmega t) (C := 1)
    (fun v => (mixtureLoss_first hm hi hl hb v).1) ?_ ?_ ?_ y
  · intro t
    rw [neg_neg]
    exact (gaussianOmega_deriv t).differentiableAt.hasDerivAt
  · exact (continuous_iff_continuousAt.mpr fun t => (gaussianOmega_second t).continuousAt).neg
  · intro t
    rw [norm_neg, Real.norm_eq_abs, abs_of_neg (gaussianOmega_deriv_range t).2]
    linarith [(gaussianOmega_deriv_range t).1, abs_nonneg t]

theorem mixtureLoss_deriv2 (y : ℝ) :
    HasDerivAt (deriv (mixtureLoss μ M)) (∫ x, -deriv gaussianOmega (M x-y) ∂μ) y :=
  (mixtureLoss_second hm hi hl hb y).2

theorem mixtureLoss_third (y : ℝ) :
    Integrable (fun x => deriv (deriv gaussianOmega) (M x-y)) μ ∧
    HasDerivAt (deriv (deriv (mixtureLoss μ M)))
      (∫ x, deriv (deriv gaussianOmega) (M x-y) ∂μ) y := by
  have he : deriv (deriv (mixtureLoss μ M)) =
      fun v => ∫ x, -deriv gaussianOmega (M x-v) ∂μ :=
    funext fun v => (mixtureLoss_deriv2 hm hi hl hb v).deriv
  rw [he]
  refine mixture_shift_deriv hm hi (f := fun t => -deriv gaussianOmega t)
    (g := deriv (deriv gaussianOmega)) (C := gaussianOmega 0)
    (fun v => (mixtureLoss_second hm hi hl hb v).1) ?_ ?_ ?_ y
  · exact fun t => (gaussianOmega_second t).differentiableAt.hasDerivAt.neg
  · have hω : Continuous gaussianOmega :=
      continuous_iff_continuousAt.mpr fun t => (gaussianOmega_deriv t).continuousAt
    have hL : Continuous millsL :=
      continuous_iff_continuousAt.mpr fun t => (millsL_deriv t).continuousAt
    have hV : Continuous millsV :=
      continuous_iff_continuousAt.mpr fun t => (millsV_deriv t).continuousAt
    have eq : deriv (deriv gaussianOmega) = fun t => gaussianOmega t * millsQ t :=
      funext fun t => (gaussianOmega_second t).deriv
    rw [eq]
    exact hω.mul ((hL.pow 2).sub hV)
  · intro t
    rw [Real.norm_eq_abs, abs_of_pos (gaussianOmega_second_pos t)]
    apply (gaussianOmega_second_lt_millsL t).le.trans
    unfold millsL
    linarith [hb t, le_abs_self t]

theorem mixtureLoss_deriv3 (y : ℝ) :
    HasDerivAt (deriv (deriv (mixtureLoss μ M)))
      (∫ x, deriv (deriv gaussianOmega) (M x-y) ∂μ) y :=
  (mixtureLoss_third hm hi hl hb y).2

end Selection
