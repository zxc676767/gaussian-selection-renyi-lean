import TriadMoments
import ScoreIntegralDensity
import Osc9Chord
noncomputable section
open Real Set MeasureTheory ProbabilityTheory
open scoped NNReal
namespace Selection

theorem osc9_ratio {x : ℝ} (hx : 0 ≤ x) :
    Monotone (fun t => gaussianPhi (t-x) / gaussianPhi t) := by
  let g := fun t => osc9Z x t-osc9Z 0 t
  have hd (t : ℝ) : HasDerivAt g (gaussianOmega (t-x)-gaussianOmega (t-0)) t :=
    (osc9_zdiff x t).sub (osc9_zdiff 0 t)
  have hm : Monotone g := by
    apply monotone_of_deriv_nonneg (fun t => (hd t).differentiableAt)
    intro t
    rw [(hd t).deriv,sub_zero]
    exact sub_nonneg.mpr (gaussianOmega_strictAnti.antitone (sub_le_self _ hx))
  intro a b hab
  have hh := exp_le_exp.mpr (hm hab)
  simp only [g,osc9Z,sub_zero,exp_sub,exp_log (gaussianPhi_pos _)] at hh
  exact hh

def osc9Density (x : ℝ) (p : ℝ → ℝ) (t : ℝ) :=
  gaussianOmega t * gaussianPhi (t-x) * p t

theorem osc9_reflect {x : ℝ} (hx : 0 ≤ x) {p : ℝ → ℝ} (hp : Monotone p)
    (hn : ∀ t, 0 ≤ p t) {t : ℝ} (ht : 0 ≤ t) :
    osc9Density x p (-t) ≤ osc9Density x p t := by
  have h : -t ≤ t := neg_le_self ht
  have hr := mul_le_mul_of_nonneg_left (osc9_ratio hx h) (gaussianPDFReal_nonneg 0 1 t)
  unfold osc9Density gaussianOmega
  rw [triad_pdf_even]
  conv_lhs => lhs; rw [div_mul_eq_mul_div]
  conv_rhs => lhs; rw [div_mul_eq_mul_div]
  rw [← mul_div_assoc,← mul_div_assoc] at hr
  exact mul_le_mul hr (hp h) (hn _) (by
    exact div_nonneg (mul_nonneg (gaussianPDFReal_nonneg _ _ _) (gaussianPhi_pos _).le)
      (gaussianPhi_pos _).le)

def osc9Measure (x : ℝ) (p : ℝ → ℝ) :=
  volume.withDensity (fun t : ℝ => ((osc9Density x p t).toNNReal : ℝ≥0))

theorem osc9_center {x : ℝ} (hx : 0 ≤ x) {p : ℝ → ℝ} (hp : Monotone p)
    (hn : ∀ t, 0 ≤ p t) : 0 ≤ ∫ t, t ∂osc9Measure x p := by
  have hm : Measurable (osc9Density x p) := by
    have hc : Continuous gaussianOmega := continuous_iff_continuousAt.mpr
      fun t => (gaussianOmega_deriv t).continuousAt
    have hz : Continuous gaussianPhi := continuous_iff_continuousAt.mpr
      fun t => (gaussianPhi_deriv t).continuousAt
    exact (hc.mul (hz.comp (continuous_id.sub continuous_const))).measurable.mul hp.measurable
  let g := fun t => osc9Density x p t*t
  have he : (∫ t, t ∂osc9Measure x p) = ∫ t, g t := by
    rw [osc9Measure,integral_withDensity_eq_integral_smul hm.real_toNNReal]
    apply integral_congr_ae
    filter_upwards with t
    have hu : 0 ≤ osc9Density x p t :=
      mul_nonneg (mul_pos (gaussianOmega_pos _) (gaussianPhi_pos _)).le (hn _)
    rw [NNReal.smul_def,smul_eq_mul,Real.coe_toNNReal _ hu]
  rw [he]
  by_cases hgi : Integrable g
  · have gi : Integrable (fun t => g (-t)) := ((Measure.measurePreserving_neg volume).integrable_comp hgi.1).mpr hgi
    have hg : 0 ≤ ∫ t, g t + g (-t) := by
      apply integral_nonneg
      intro t
      rcases le_total 0 t with h|h
      · have h' := mul_le_mul_of_nonneg_right (osc9_reflect hx hp hn h) h
        change 0 ≤ g t + g (-t)
        unfold g
        linarith only [h']
      have h' := osc9_reflect hx hp hn (neg_nonneg.mpr h)
      rw [neg_neg] at h'
      change 0 ≤ g t + g (-t)
      unfold g
      linarith only [mul_le_mul_of_nonpos_right h' h]
    rw [integral_add hgi gi,integral_neg_eq_self] at hg
    linarith only [hg]
  rw [integral_undef hgi]

end Selection
