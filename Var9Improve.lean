import Var9Positive
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology
namespace Selection

theorem var9_left_rise {f : ℝ → ℝ} {c : ℝ} (hd : HasDerivAt f c 0)
    (hc : c < 0) : ∀ᶠ s in 𝓝[<] (0:ℝ), f 0 < f s := by
  filter_upwards [hd.tendsto_slope_zero_left.eventually (gt_mem_nhds hc),
    self_mem_nhdsWithin] with s hs h
  have hn : s < 0 := h
  rw [smul_eq_mul,zero_add] at hs
  by_contra! he
  exact not_lt_of_ge (mul_nonneg_of_nonpos_of_nonpos (inv_nonpos.mpr hn.le) (sub_nonpos.mpr he)) hs

theorem var9_mix_rise {x : ℝ} (hx : 0 ≤ x) {p : ℝ → ℝ}
    (hp : Monotone p) (hb : BddAbove (range p)) (hn : ∀ t, 0 ≤ p t)
    [IsProbabilityMeasure (osc9Measure x p)]
    {m q r : ℝ} (he : ∫ t, millsL t ∂osc9Measure x p = m)
    (hg : ∫ t, millsQ t ∂osc9Measure x p = q)
    (hr : ∫ t, wr9R t ∂osc9Measure x p = r)
    (hm : m < 5) (h : Var9Local (osc9Measure x p) x m q r)
    {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hv : ∀ᵐ t ∂ν, ∃ u < t, 0 < p u) :
    ∀ᶠ s in 𝓝[<] (0:ℝ), var9Moment (osc9Measure x p) (var9Avg x ν) millsL s < 5 ∧
      osc9D m q r < var9Path (osc9Measure x p) (var9Avg x ν) 0 s := by
  have hh := var9_hinges hx hp hb hn he hg hr hm h
  have hh' := (pg9_variation hx hp hb hn he hg hr 0 rfl hh).2.2.1
  have hf := pg9_F m q (osc9D m q r) 0
  have hp' := var9_positive_mix hf.1 ((hf.mul (pg9_Z x)).integral hx hp hn hb) (ν := ν)
    (hv.mono fun t ht => hh' t ht)
  have il := pg9_L.integral hx hp hn hb
  have iq := pg9_Q.integral hx hp hn hb
  have ir := pg9_R.integral hx hp hn hb
  have hm' := (osc9_automatic (Pg9.arg.integral hx hp hn hb) il iq (osc9_center hx hp hn)).1
  rw [he] at hm'
  have ha := var9_avg_pg x ν
  obtain ⟨hc,hd⟩ := var9_path_diff ha.1 (var9_avg_nonneg x ν)
    (ha.integral hx hp hn hb) il iq ir ((pg9_L.mul ha).integral hx hp hn hb)
    ((pg9_Q.mul ha).integral hx hp hn hb) ((pg9_R.mul ha).integral hx hp hn hb)
    hm' he hg hr 0
  have hs : ∀ᶠ s in 𝓝 (0:ℝ), var9Moment (osc9Measure x p) (var9Avg x ν) millsL s < 5 :=
    hc.eventually (gt_mem_nhds ((var9_at_zero _ _ _).trans_lt (he.trans_lt hm)))
  refine (hs.filter_mono nhdsWithin_le_nhds).and ?_
  have ht := var9_left_rise hd (neg_neg_of_pos hp')
  simpa only [var9Path,var9Cost,var9_at_zero,he,hg,hr,zero_mul,sub_zero] using ht

end Selection
