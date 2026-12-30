import Slide10Cov
import Slide10Form
import Cap10Max

noncomputable section
open Set Real MeasureTheory ProbabilityTheory Filter
open scoped Topology
namespace Selection

def slide10L (x : ℝ) (p : ℝ → ℝ) :=
  -act9B (osc9Measure x p) (cap10M x p) (cap10Int x p millsQ)
    (cap10Int x p wr9R) (slide10H x) /
      act9A (osc9Measure x p) (cap10M x p) (slide10H x)

def slide10F (x : ℝ) (p : ℝ → ℝ) :=
  osc9Variation (cap10M x p) (cap10Int x p millsQ) (cap10D x p) (slide10L x p)

theorem slide10_lever {x : ℝ} {p : ℝ → ℝ} (h : Cap10Law x p) :
    0 < act9A (osc9Measure x p) (cap10M x p) (slide10H x) :=
  slide10_cov h (slide10_h x) (fun _ _ ht => neg_lt_neg (osc9_zmono x ht))

theorem slide10_sign {x k d : ℝ} {p : ℝ → ℝ} (h : Cap10Law x p) (hb : Cap10Best x p)
    (hk : 0 < k) (hp : ∀ t, cap10Free p t → log (p t) = k*osc9Z x t+d) :
    act9Pair (osc9Measure x p) (slide10F x p) (slide10W x) < 0 := by
  letI := h.prob
  let μ := osc9Measure x p
  let m := cap10M x p
  let q := cap10Int x p millsQ
  let r := cap10Int x p wr9R
  have he : ∫ t, millsL t ∂μ = m := cap10_convert x h.mono h.nn _
  have hg : ∫ t, millsQ t ∂μ = q := cap10_convert x h.mono h.nn _
  have hr : ∫ t, wr9R t ∂μ = r := cap10_convert x h.mono h.nn _
  have hi := act9_finite h.offset h.mono h.bdd h.nn
  have hf : slide10F x p = osc9Variation m q (osc9D m q r) (slide10L x p) := rfl
  have ha := slide10_lever h
  have h0 : act9Pair μ (slide10F x p) (slide10H x) = 0 := by
    rw [hf,act9_variation hi (slide10_h x),slide10L,div_mul_cancel₀ _ ha.ne']
    exact add_neg_cancel _
  have hz : (∫ t, slide10F x p t*osc9Z x t ∂μ) = 0 := by
    simpa only [act9Pair,slide10H,mul_neg,integral_neg,neg_eq_zero] using h0
  obtain ⟨hc,hm,hg',hm'⟩ := slide10_linear (cap10_convex x p) hk.le d
  have hw := cap10_win (f := fun z => k*z+d) h hp (hb x)
  have h1 : Osc9Hinges μ (slide10F x p) (osc9Z x) := by
    intro t
    change 0 ≤ act9Pair μ (slide10F x p) (var9H x t)
    rw [hf,act9_variation hi (var9_major x t)]
    apply act9_weight (act9_cov h.offset h.mono h.bdd h.nn he t) ha
    exact act9_adjust (H := fun z => -z) h.offset h.mono h.bdd h.nn he hg hr h.cap
      hc hm hw hk (by rintro _ ⟨u,rfl,_⟩;exact slide10_pos x u) hg' hm' (slide10_h x) t
  exact (pg9_variation h.offset h.mono h.bdd h.nn he hg hr (slide10L x p) hf h1).2.2.2 hz

end Selection
