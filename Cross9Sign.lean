import MillsBarrier

/-! A sign propagation lemma for a triangular system along the Gaussian curve. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection
variable {f g a b : ℝ → ℝ} {x y : ℝ}

theorem cross9_segment (hf : Differentiable ℝ f)
    (hxy : x < y) (hx : 0 ≤ f x)
    (hd : ∀ z ∈ Ioc x y, f z ≤ 0 → 0 < deriv f z) : 0 < f y := by
  by_contra! hn
  obtain ⟨t,ht',ht⟩ := left_decrease_witness (hf y).hasDerivAt
    (hd y ⟨hxy,le_rfl⟩ hn) hxy
  obtain ⟨u,hu,hm⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hxy.le)
    hf.continuous.continuousOn
  have hut := isMinOn_iff.mp hm t ht'
  have hneg := hut.trans_lt (ht.trans_le hn)
  have hxu : x < u := lt_of_le_of_ne hu.1 (by intro he;rw [← he] at hneg; exact not_lt_of_ge hx hneg)
  obtain ⟨w,hw,hw'⟩ := left_decrease_witness (hf u).hasDerivAt
    (hd u ⟨hxu,hu.2⟩ hneg.le) hxu
  exact (not_le_of_gt hw') (isMinOn_iff.mp hm w ⟨hw.1,hw.2.trans hu.2⟩)

theorem cross9_rise (hf : Differentiable ℝ f)
    (hxy : x < y) (hx : 0 < f x)
    (hd : ∀ z ∈ Ioc x y, f z = 0 → 0 < deriv f z) : 0 < f y := by
  by_contra! hn
  have hzero : (Icc x y ∩ f ⁻¹' ({0} : Set ℝ)).Nonempty := by
    obtain ⟨t,ht,he⟩ := intermediate_value_Icc' hxy.le hf.continuous.continuousOn
      (show (0:ℝ) ∈ Icc (f y) (f x) from ⟨hn,hx.le⟩)
    exact ⟨t,ht,he⟩
  obtain ⟨u,hu,hm⟩ := (isCompact_Icc.inter_right (isClosed_singleton.preimage hf.continuous)).exists_isMinOn
    hzero continuous_id.continuousOn
  have he : f u = 0 := hu.2
  have hxu : x < u := lt_of_le_of_ne hu.1.1 (fun h => hx.ne ((congrArg f h).trans he).symm)
  obtain ⟨w,hw,hw'⟩ := left_decrease_witness (hf u).hasDerivAt
    (hd u ⟨hxu,hu.1.2⟩ he) hxu
  have hwz := hw'.trans_eq he
  obtain ⟨t,ht,ht'⟩ := intermediate_value_Icc' hw.1 hf.continuous.continuousOn
    (show (0:ℝ) ∈ Icc (f w) (f x) from ⟨hwz.le,hx.le⟩)
  have hut : u ≤ t := isMinOn_iff.mp hm t ⟨⟨ht.1,ht.2.trans (hw.2.trans hu.1.2)⟩,ht'⟩
  rw [le_antisymm hw.2 (hut.trans ht.2)] at hw'
  exact (lt_irrefl _) hw'

theorem cross9_left (hf : Differentiable ℝ f) (hl : Tendsto f atBot (𝓝 0))
    (he : ∀ᶠ z in atBot, f z ≤ 0 → 0 < deriv f z)
    (hd : ∀ z ≤ y, f z = 0 → 0 < deriv f z) : 0 < f y := by
  obtain ⟨a,ha⟩ := eventually_atBot.1 (he.and (eventually_lt_atBot y))
  have hay := (ha a le_rfl).2
  refine cross9_rise hf hay ?_ (fun z hz => hd z hz.2)
  by_contra! hn
  obtain ⟨t,ht,ht'⟩ := left_decrease_witness (hf a).hasDerivAt
    ((ha a le_rfl).1 hn) (show a-1<a by linarith)
  have htn := ht'.trans_le hn
  obtain ⟨z,hz,hz'⟩ := ((eventually_lt_atBot t).and
    (hl.eventually (lt_mem_nhds htn))).exists
  exact (not_le_of_gt (cross9_segment (f := fun u => f u - f t) (hf.sub_const _)
    hz (sub_nonneg.mpr hz'.le) (by
      intro u hu hu'
      rw [deriv_sub_const]
      exact (ha u (hu.2.trans ht.2)).1 ((sub_nonpos.mp hu').trans htn.le)))) (sub_self _).le

end Selection
