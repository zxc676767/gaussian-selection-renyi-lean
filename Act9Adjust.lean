import Act9Match
import Act9Opt
import Act9Cov
noncomputable section
open Real Set MeasureTheory Filter
open scoped Topology
namespace Selection

theorem act9_adjust {x : ℝ} (hx : 0 ≤ x) {p : ℝ → ℝ}
    (hp : Monotone p) (hb : BddAbove (range p)) (hn : ∀ t, 0 ≤ p t)
    [IsProbabilityMeasure (osc9Measure x p)]
    {m q r : ℝ} (he : ∫ t, millsL t ∂osc9Measure x p = m)
    (hg : ∫ t, millsQ t ∂osc9Measure x p = q)
    (hr : ∫ t, wr9R t ∂osc9Measure x p = r)
    (hm : m ≤ 5) {S : Set ℝ} {f H : ℝ → ℝ}
    (hf : ConcaveOn ℝ S f) (hmf : MonotoneOn f S)
    (h : Mix9Win (osc9Measure x p) x S f m q r)
    {D : ℝ} (hd : 0 < D) (hh : ∀ z ∈ S, 0 ≤ H z)
    (hc : ConcaveOn ℝ S (fun z => f z+D*H z)) (hmo : MonotoneOn (fun z => f z+D*H z) S)
    (hH : Pg9 (fun u => H (osc9Z x u))) (t K : ℝ) (hk : 0 ≤ K)
    (hu : act9A (osc9Measure x p) m (var9H x t) -
      K*act9A (osc9Measure x p) m (fun u => H (osc9Z x u)) < 0) :
    0 ≤ act9B (osc9Measure x p) m q r (var9H x t) -
      K*act9B (osc9Measure x p) m q r (fun u => H (osc9Z x u)) := by
  have hi := act9_finite hx hp hb hn
  have hm' := (osc9_automatic (hi Pg9.arg) (hi pg9_L) (hi pg9_Q) (osc9_center hx hp hn)).1
  rw [he] at hm'
  apply act9_opt hi (var9_major x t) (fun _ => le_max_right _ _) hH hm' hm he hg hr hu
  have hs : ∀ᶠ s in 𝓝 (0:ℝ), s*K < D :=
    (continuous_id.mul (continuous_const (y := K))).continuousAt.eventually
      (gt_mem_nhds (by simpa using hd : (0:ℝ)*K < D))
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds hs] with s hs0 hsk
  have hs' := (mem_Ioi.mp hs0).le
  obtain ⟨hw,hw',hc',hn'⟩ := act9_feasible hs' hk (le_of_lt hsk) hh hf hmf hc hmo x t hH
  have hwin := h _ hw hw' hc' hn'
  rw [act9_match hi hs' K hH pg9_L t,act9_match hi hs' K hH pg9_Q t,
    act9_match hi hs' K hH pg9_R t] at hwin
  simpa only [act9Cost,var9Cost,zero_mul,sub_zero] using hwin

end Selection
