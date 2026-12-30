import Mathlib.MeasureTheory.Integral.Bochner
import Mathlib.Analysis.Calculus.MeanValue
noncomputable section
open Set MeasureTheory Filter
open scoped Topology
namespace Selection

structure Osc9Domain (μ : Measure ℝ) (S : Set ℝ) : Prop where
  carried : ∀ᵐ x ∂μ, x ∈ S
  positive : ∀ x ∈ S, ∀ U ∈ 𝓝 x, 0 < μ U
  cofinal : ∀ x : ℝ, ∃ y ∈ S, x ≤ y

variable {μ : Measure ℝ} {S : Set ℝ} {f z : ℝ → ℝ}

theorem Osc9Domain.neg (h : Osc9Domain μ S) (hc : Continuous f)
    (hi : Integrable f μ) (hn : ∀ u ∈ S, f u ≤ 0)
    {x : ℝ} (hxs : x ∈ S) (hx : f x < 0) : ∫ u, f u ∂μ < 0 := by
  have hh : 0 ≤ᵐ[μ] -f := by
    filter_upwards [h.carried] with u hu
    exact neg_nonneg.mpr (hn u hu)
  have he : 0 < μ (Function.support (-f)) := by
    apply h.positive x hxs
    filter_upwards [hc.continuousAt.eventually (gt_mem_nhds hx)] with u hu
    exact neg_ne_zero.mpr hu.ne
  have hh' := (integral_pos_iff_support_of_nonneg_ae hh hi.neg).mpr he
  change 0 < ∫ u, -(f u) ∂μ at hh'
  rwa [integral_neg,neg_pos] at hh'

def Osc9Hinges (μ : Measure ℝ) (f z : ℝ → ℝ) : Prop :=
  ∀ t, 0 ≤ ∫ u, f u * max (z t-z u) 0 ∂μ

theorem Osc9Domain.left (h : Osc9Domain μ S) (hc : Continuous f)
    (hz : Continuous z) (hm : StrictMono z) (hi : Integrable f μ)
    (hiz : Integrable (fun u => f u*z u) μ) (hh : Osc9Hinges μ f z)
    (x : ℝ) (hxs : x ∈ S) (hx : f x < 0) : ∃ t < x, 0 < f t := by
  by_contra! he
  obtain ⟨δ,hδ,hd⟩ := Metric.eventually_nhds_iff.mp
    (hc.continuousAt.eventually (gt_mem_nhds hx))
  let t := x+δ/2
  have ht : x < t := by unfold t;linarith
  let g := fun u => f u * max (z t-z u) 0
  have hg : Continuous g := hc.mul ((continuous_const.sub hz).max continuous_const)
  have hgi : Integrable g μ := by
    apply (((hi.mul_const (z t)).sub hiz).abs).mono' hg.aestronglyMeasurable
    filter_upwards with u
    change ‖f u * max (z t-z u) 0‖ ≤ |f u*z t - f u*z u|
    rw [← mul_sub,Real.norm_eq_abs]
    rcases le_total (z t-z u) 0 with e|e
    · rw [max_eq_right e,mul_zero,abs_zero];exact abs_nonneg _
    rw [max_eq_left e]
  have hgn (u : ℝ) (_hu : u ∈ S) : g u ≤ 0 := by
    unfold g
    rcases le_or_gt t u with e|e
    · rw [max_eq_right (sub_nonpos.mpr (hm.monotone e)),mul_zero]
    apply mul_nonpos_of_nonpos_of_nonneg _ (le_max_right _ _)
    rcases lt_or_ge u x with hux|hux
    · exact he u hux
    exact (hd (y := u) (by
      rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr hux)]
      unfold t at e
      linarith only [hδ,e])).le
  exact not_lt_of_ge (hh t) (h.neg hg hgi hgn hxs
    (mul_neg_of_neg_of_pos hx ((sub_pos.mpr (hm ht)).trans_le (le_max_left _ _))))

end Selection
