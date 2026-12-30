import Var9Core
import Pg9Variation

noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology
namespace Selection

def var9H (x t u : ℝ) := max (osc9Z x t-osc9Z x u) 0

theorem var9_major (x t : ℝ) : Pg9 (var9H x t) := by
  have hu := (Pg9.cn (osc9Z x t)).sub (pg9_Z x)
  apply hu.abs.mono (hu.1.max continuous_const)
  intro u
  rw [abs_of_nonneg (le_max_right _ _)]
  exact max_le (le_abs_self _) (abs_nonneg _)

def Var9Local (μ : Measure ℝ) (x m q r : ℝ) : Prop :=
  ∀ t, ∀ᶠ s in 𝓝[>] (0:ℝ),
    var9Moment μ (var9H x t) millsL s ≤ 5 →
      var9Path μ (var9H x t) 0 s ≤ osc9D m q r

theorem var9_hinges {x : ℝ} (hx : 0 ≤ x) {p : ℝ → ℝ}
    (hp : Monotone p) (hb : BddAbove (range p)) (hn : ∀ t, 0 ≤ p t)
    [IsProbabilityMeasure (osc9Measure x p)]
    {m q r : ℝ} (he : ∫ t, millsL t ∂osc9Measure x p = m)
    (hg : ∫ t, millsQ t ∂osc9Measure x p = q)
    (hr : ∫ t, wr9R t ∂osc9Measure x p = r)
    (hm : m < 5) (h : Var9Local (osc9Measure x p) x m q r) :
    Osc9Hinges (osc9Measure x p) (osc9Variation m q (osc9D m q r) 0) (osc9Z x) := by
  have il := pg9_L.integral hx hp hn hb
  have iq := pg9_Q.integral hx hp hn hb
  have ir := pg9_R.integral hx hp hn hb
  have hm' := (osc9_automatic (Pg9.arg.integral hx hp hn hb) il iq (osc9_center hx hp hn)).1
  rw [he] at hm'
  intro t
  have ha := var9_major x t
  obtain ⟨hc,hd⟩ := var9_path_diff ha.1 (fun _ => le_max_right _ _)
    (ha.integral hx hp hn hb) il iq ir ((pg9_L.mul ha).integral hx hp hn hb)
    ((pg9_Q.mul ha).integral hx hp hn hb) ((pg9_R.mul ha).integral hx hp hn hb)
    hm' he hg hr 0
  apply neg_nonpos.mp
  apply var9_right_nonpos hd
  have hs : ∀ᶠ s in 𝓝 (0:ℝ), var9Moment (osc9Measure x p) (var9H x t) millsL s < 5 :=
    hc.eventually (gt_mem_nhds ((var9_at_zero _ _ _).trans_lt (he.trans_lt hm)))
  filter_upwards [h t,mem_nhdsWithin_of_mem_nhds hs] with s hs' h5
  simpa only [var9Path,var9Cost,var9_at_zero,he,hg,hr,zero_mul,sub_zero] using hs' (le_of_lt h5)

end Selection
