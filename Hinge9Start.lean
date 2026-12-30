import Osc9Domain
import Mathlib.Data.Set.Card

noncomputable section
open Set MeasureTheory Filter
namespace Selection
variable {μ : Measure ℝ} {S : Set ℝ} {f z : ℝ → ℝ}

def hinge9 (f z : ℝ → ℝ) (t u : ℝ) := f u * max (z t-z u) 0
def hinge9B (μ : Measure ℝ) (f z : ℝ → ℝ) (t : ℝ) := ∫ u, hinge9 f z t u ∂μ

theorem hinge9_integrable (hc : Continuous f) (hz : Continuous z) (hi : Integrable f μ)
    (hiz : Integrable (fun u => f u*z u) μ) (t : ℝ) : Integrable (hinge9 f z t) μ := by
  have hg : Continuous (hinge9 f z t) := hc.mul ((continuous_const.sub hz).max continuous_const)
  apply (((hi.mul_const (z t)).sub hiz).abs).mono' hg.aestronglyMeasurable
  filter_upwards with u
  change ‖f u * max (z t-z u) 0‖ ≤ |f u*z t - f u*z u|
  rw [← mul_sub,Real.norm_eq_abs]
  rcases le_total (z t-z u) 0 with e|e
  · rw [max_eq_right e,mul_zero,abs_zero];exact abs_nonneg _
  rw [max_eq_left e]

theorem Osc9Domain.pos (h : Osc9Domain μ S) (hc : Continuous f)
    (hi : Integrable f μ) (hn : ∀ u ∈ S, 0 ≤ f u)
    {x : ℝ} (hxs : x ∈ S) (hx : 0 < f x) : 0 < ∫ u, f u ∂μ := by
  have he := h.neg (f := fun u => -f u) hc.neg hi.neg
    (fun u hu => neg_nonpos.mpr (hn u hu)) hxs (neg_neg_of_pos hx)
  rwa [integral_neg,neg_lt_zero] at he

theorem hinge9_left (h : Osc9Domain μ S) (hc : Continuous f) (hz : Continuous z)
    (hm : StrictMono z) (hi : Integrable f μ) (hiz : Integrable (fun u => f u*z u) μ)
    (hf : {u | f u = 0}.Finite) {t : ℝ} (hs : ∃ r < t, Ioo r t ⊆ S)
    (hn : ∀ u ∈ S, u < t → 0 ≤ f u) : 0 < hinge9B μ f z t := by
  obtain ⟨r,hr,hr'⟩ := hs
  have hx : ∃ x ∈ Ioo r t, f x ≠ 0 := by
    by_contra! he
    exact (Ioo_infinite hr) (hf.subset (fun u hu => he u hu))
  obtain ⟨x,hx,hx'⟩ := hx
  have hx0 := lt_of_le_of_ne (hn x (hr' hx) hx.2) (Ne.symm hx')
  refine h.pos (f := hinge9 f z t) (hc.mul ((continuous_const.sub hz).max continuous_const))
    (hinge9_integrable hc hz hi hiz t) ?_ (hr' hx)
    (mul_pos hx0 ((sub_pos.mpr (hm hx.2)).trans_le (le_max_left _ _)))
  intro u hu
  unfold hinge9
  rcases lt_or_ge u t with he|he
  · exact mul_nonneg (hn u hu he) (le_max_right _ _)
  rw [max_eq_right (sub_nonpos.mpr (hm.monotone he)),mul_zero]

end Selection
