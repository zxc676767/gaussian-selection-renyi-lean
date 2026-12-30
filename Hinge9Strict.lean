import Hinge9Right
import Hinge9Mid
import Osc9Low
noncomputable section
open Set MeasureTheory Filter
open scoped ENat
namespace Selection
variable {μ : Measure ℝ} {S : Set ℝ} {f z : ℝ → ℝ}

theorem hinge9_positive (h : Osc9Domain μ S) (hc : Continuous f)
    (hp : Osc9Shape f) (ht : ∀ᶠ u in atTop, 0 < f u) (hz : Continuous z)
    (hm : StrictMono z) (hi : Integrable f μ) (hiz : Integrable (fun u => f u*z u) μ)
    (hf : ∫ u, f u ∂μ = 0) (hh : Osc9Hinges μ f z) (hfin : {u | f u = 0}.Finite)
    {t : ℝ} (hs : ∃ r < t, Ioo r t ⊆ S) : 0 < hinge9B μ f z t := by
  obtain ⟨u,hu,hn⟩ := h.exists_neg hc hi hf ht
  obtain ⟨v,hv,hv'⟩ := ((eventually_gt_atTop u).and ht).exists
  obtain ⟨a,b,_,h1,h2⟩ := osc9_pattern hc hp (h.left hc hz hm hi hiz hh) hu hn hv hv'
  have hr (x : ℝ) (hx : b ≤ x) : 0 < hinge9B μ f z x :=
    hinge9_right h hc hz hm hi hiz hf ht hh
      (fun w hw hxw => h2 w hw (fun he => (not_lt_of_ge (hx.trans hxw.le)) he.2))
  rcases le_or_gt t a with he|he
  · exact hinge9_left h hc hz hm hi hiz hfin hs
      (fun w hw hwt => h2 w hw (fun e => (not_lt_of_ge (hwt.le.trans he)) e.1))
  rcases le_or_gt b t with hb|hb
  · exact hr t hb
  exact hinge9_mid hc hz hm hi hiz (hh a) (hr b le_rfl) he hb h1

theorem hinge9_low {m q : ℝ} (hm : 0 < m) (hq : m^2 ≤ 4*q) (d l x : ℝ)
    (h : Osc9Domain μ S) (hi : Integrable (osc9Variation m q d l) μ)
    (hiz : Integrable (fun u => osc9Variation m q d l u*osc9Z x u) μ)
    (hf : ∫ u, osc9Variation m q d l u ∂μ = 0)
    (hh : Osc9Hinges μ (osc9Variation m q d l) (osc9Z x))
    {t : ℝ} (hs : ∃ r < t, Ioo r t ⊆ S) :
    0 < hinge9B μ (osc9Variation m q d l) (osc9Z x) t := by
  have he : osc9Variation m q d l = osc9F (-d-m*q+l*m) (q+2*q^2/m^2-l) (m-4*q/m) :=
    funext (osc9_coordinate m q d l)
  have hc : m-4*q/m ≤ 0 := sub_nonpos.mpr ((le_div_iff₀ hm).mpr (by rwa [← sq]))
  have hfin : {u | osc9Variation m q d l u = 0}.Finite := by
    have hs' : {y : ℝ | 0 < y ∧ tail9Variation m q d l y = 0}.Finite := by
      apply finite_of_encard_le_coe (k := 3)
      norm_num
      exact tail9_variation_zero hm hq d l
    exact (hs'.preimage millsL_strict.injective.injOn).subset (fun u hu => ⟨millsL_pos u,hu⟩)
  rw [he] at hi hiz hf hh hfin ⊢
  exact hinge9_positive h (osc9_cont _ _ _) (osc9_shape _ _ _ hc) (osc9_limit _ _ _)
    (continuous_iff_continuousAt.mpr fun t => (osc9_zdiff x t).continuousAt)
    (osc9_zmono x) hi hiz hf hh hfin hs

end Selection
