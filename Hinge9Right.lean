import Hinge9Start

noncomputable section
open Set MeasureTheory Filter
namespace Selection
variable {μ : Measure ℝ} {S : Set ℝ} {f z : ℝ → ℝ}

theorem hinge9_right (h : Osc9Domain μ S) (hc : Continuous f) (hz : Continuous z)
    (hm : StrictMono z) (hi : Integrable f μ) (hiz : Integrable (fun u => f u*z u) μ)
    (hf : ∫ u, f u ∂μ = 0) (ht : ∀ᶠ u in atTop, 0 < f u) (hh : Osc9Hinges μ f z)
    {t : ℝ} (hn : ∀ u ∈ S, t < u → 0 ≤ f u) : 0 < hinge9B μ f z t := by
  obtain ⟨w,hw⟩ := eventually_atTop.mp ((eventually_gt_atTop t).and ht)
  obtain ⟨s,hs,hs'⟩ := h.cofinal w
  obtain ⟨hts,hfs⟩ := hw s hs'
  let g := fun u => hinge9 f z t u - hinge9 f z s u + (z s-z t)*f u
  have he (u : ℝ) : g u = f u *
      (max (z t-z u) 0 - max (z s-z u) 0 + (z s-z t)) := by
    unfold g hinge9
    ring
  have ch (r : ℝ) : Continuous (hinge9 f z r) := hc.mul ((continuous_const.sub hz).max continuous_const)
  have cg : Continuous g := ((ch t).sub (ch s)).add (continuous_const.mul hc)
  have ih := hinge9_integrable hc hz hi hiz
  have ig : Integrable g μ := ((ih t).sub (ih s)).add (hi.const_mul _)
  have hp (u : ℝ) (hu : u ∈ S) : 0 ≤ g u := by
    rw [he]
    rcases le_or_gt u t with h0|h0
    · rw [max_eq_left (sub_nonneg.mpr (hm.monotone h0)),
        max_eq_left (sub_nonneg.mpr (hm.monotone (h0.trans hts.le)))]
      exact le_of_eq (by ring)
    apply mul_nonneg (hn u hu h0)
    rw [max_eq_right (sub_nonpos.mpr (hm h0).le)]
    have hh' : max (z s-z u) 0 ≤ z s-z t :=
      max_le (sub_le_sub_left (hm h0).le _) (sub_nonneg.mpr (hm hts).le)
    linarith only [hh']
  have hgs : 0 < g s := by
    rw [he,max_eq_right (sub_nonpos.mpr (hm hts).le),sub_self,max_self,sub_zero,zero_add]
    exact mul_pos hfs (sub_pos.mpr (hm hts))
  have he' := h.pos cg ig hp hs hgs
  unfold g at he'
  erw [integral_add ((ih t).sub (ih s)) (hi.const_mul (z s-z t)),integral_sub (ih t) (ih s),
    integral_mul_left,hf,mul_zero,add_zero] at he'
  exact (show 0 ≤ hinge9B μ f z s from hh s).trans_lt (sub_pos.mp he')

end Selection
