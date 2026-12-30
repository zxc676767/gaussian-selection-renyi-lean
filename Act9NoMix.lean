import Act9Adjust
noncomputable section
open Real Set MeasureTheory Filter
namespace Selection

theorem act9_no_mix {x : ℝ} (hx : 0 ≤ x) {p : ℝ → ℝ}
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
    {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hv : ∀ᵐ t ∂ν, ∃ u < t, 0 < p u)
    (hH : ∀ t, H (osc9Z x t) = var9Avg x ν t) : False := by
  let μ := osc9Measure x p
  let a := fun t => H (osc9Z x t)
  have ha : a = var9Avg x ν := funext hH
  have hmz : Pg9 a := ha.symm ▸ var9_avg_pg x ν
  have hi := act9_finite hx hp hb hn
  have hU : 0 < act9A μ m a := by rw [ha];exact act9_mix_cov hx hp hb hn he hv
  let l := -act9B μ m q r a / act9A μ m a
  let F := osc9Variation m q (osc9D m q r) l
  have h1 : act9Pair μ F a = 0 := by
    unfold F l
    rw [act9_variation hi hmz,div_mul_cancel₀ _ hU.ne',add_neg_cancel]
  have h2 : Osc9Hinges μ F (osc9Z x) := by
    intro t
    change 0 ≤ act9Pair μ F (var9H x t)
    unfold F l
    rw [act9_variation hi (var9_major x t)]
    refine act9_weight (act9_cov hx hp hb hn he t) hU ?_
    exact act9_adjust hx hp hb hn he hg hr hm hf hmf h hd hh hc hmo hmz t
  have h3 := (pg9_variation hx hp hb hn he hg hr l rfl h2).2.2.1
  have h4 := pg9_F m q (osc9D m q r) l
  have h5 := var9_positive_mix h4.1 (hi (h4.mul (pg9_Z x))) (ν := ν)
    (hv.mono fun t ht => h3 t ht)
  rw [ha] at h1
  exact h5.ne h1.symm

end Selection
