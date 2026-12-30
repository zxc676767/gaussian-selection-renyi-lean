import Osc9Domain
import Osc9Pattern
import Osc9Chord

noncomputable section
open Set MeasureTheory Filter
namespace Selection
variable {μ : Measure ℝ} {S : Set ℝ} {f : ℝ → ℝ}

theorem Osc9Domain.exists_neg (h : Osc9Domain μ S)
    (hc : Continuous f) (hi : Integrable f μ) (hf : ∫ u, f u ∂μ = 0)
    (ht : ∀ᶠ t in atTop, 0 < f t) : ∃ u ∈ S, f u < 0 := by
  by_contra! hn
  obtain ⟨x,hx⟩ := eventually_atTop.mp ht
  obtain ⟨y,hy,hy'⟩ := h.cofinal x
  have he := h.neg (f := fun u => -f u) hc.neg hi.neg (fun u hu => neg_nonpos.mpr (hn u hu))
    hy (neg_neg_of_pos (hx y hy'))
  rw [integral_neg,hf,neg_zero] at he
  exact (lt_irrefl _) he

theorem Osc9Domain.test (h : Osc9Domain μ S) (x : ℝ)
    (hc : Continuous f) (hp : Osc9Shape f) (ht : ∀ᶠ t in atTop, 0 < f t)
    (hi : Integrable f μ) (hiz : Integrable (fun u => f u*osc9Z x u) μ)
    (hiw : Integrable (fun u => f u*gaussianOmega (u-x)) μ)
    (hf : ∫ u, f u ∂μ = 0) (hz : ∫ u, f u*osc9Z x u ∂μ = 0)
    (hh : Osc9Hinges μ f (osc9Z x)) :
    ∫ u, f u*gaussianOmega (u-x) ∂μ < 0 := by
  have cz : Continuous (osc9Z x) := continuous_iff_continuousAt.mpr
    fun t => (osc9_zdiff x t).continuousAt
  have cw : Continuous (fun u => gaussianOmega (u-x)) :=
    (continuous_iff_continuousAt.mpr fun t => (gaussianOmega_deriv t).continuousAt).comp
      (continuous_id.sub continuous_const)
  obtain ⟨u,hu,hn⟩ := h.exists_neg hc hi hf ht
  obtain ⟨v,hv,hv'⟩ := ((eventually_gt_atTop u).and ht).exists
  obtain ⟨a,b,hab,h1,h2⟩ := osc9_pattern hc hp (h.left hc cz (osc9_zmono x) hi hiz hh)
    hu hn hv hv'
  obtain ⟨k,c,hk,hk'⟩ := osc9_chord x (hab.1.trans hab.2)
  let g := fun t => f t*gaussianOmega (t-x) - k*(f t*osc9Z x t) - c*f t
  have he (t : ℝ) : g t = f t * (gaussianOmega (t-x)-k*osc9Z x t-c) := by unfold g;ring
  have hg : Continuous g :=
    ((hc.mul cw).sub (continuous_const.mul (hc.mul cz))).sub (continuous_const.mul hc)
  have hgi : Integrable g μ := (hiw.sub (hiz.const_mul k)).sub (hi.const_mul c)
  have hgn (t : ℝ) (hts : t ∈ S) : g t ≤ 0 := by
    rw [he]
    by_cases htb : t ∈ Ioo a b
    · exact (mul_neg_of_neg_of_pos (h1 t htb) (hk t htb)).le
    exact mul_nonpos_of_nonneg_of_nonpos (h2 t hts htb) (hk' t htb)
  have ht' := h.neg hg hgi hgn hu (by rw [he];exact mul_neg_of_neg_of_pos hn (hk u hab))
  unfold g at ht'
  erw [integral_sub (hiw.sub (hiz.const_mul k)) (hi.const_mul c),integral_sub hiw (hiz.const_mul k),
    integral_mul_left,integral_mul_left,hf,hz,mul_zero,mul_zero,sub_zero,sub_zero] at ht'
  exact ht'

end Selection
