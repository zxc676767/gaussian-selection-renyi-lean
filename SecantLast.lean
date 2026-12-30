import SecantCritical

/-! An alternative to taking the supremum of a final crossing. A compact
minimum argument requires no analyticity or behavior at infinity. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {f D w : ℝ → ℝ}

theorem left_drop_of_factor (hc : ContinuousOn f (Ici 0))
    (hd : ∀ t : ℝ, 0 < t → HasDerivAt f (w t * D t) t)
    (hw : ∀ t : ℝ, 0 < t → 0 < w t)
    (hD : ∀ t : ℝ, 0 < t → ContinuousAt D t)
    {x : ℝ} (hx : 0 < x) (hxD : 0 ≤ D x) (hneg : D x = 0 → deriv D x < 0) :
    ∃ u ∈ Ico 0 x, f u < f x := by
  have hn : {t | 0 < D t} ∈ 𝓝[<] x := by
    rcases hxD.eq_or_lt with he | he
    · have hneg' := hneg he.symm
      have hdf : DifferentiableAt ℝ D x := by
        by_contra hh
        exact hneg'.ne (deriv_zero_of_not_differentiableAt hh)
      have hs : ∀ᶠ t in 𝓝[<] x, slope D x t < 0 :=
        ((hasDerivAt_iff_tendsto_slope.mp hdf.hasDerivAt).mono_left
          (nhdsLT_le_nhdsNE x)).eventually (gt_mem_nhds hneg')
      filter_upwards [hs, self_mem_nhdsWithin] with t ht htx
      rw [slope_def_field, ← he, sub_zero, div_lt_iff_of_neg (sub_neg.mpr htx), zero_mul] at ht
      exact ht
    exact mem_nhdsWithin_of_mem_nhds ((hD x hx).preimage_mem_nhds (lt_mem_nhds he))
  obtain ⟨a, ha, has⟩ := (mem_nhdsLT_iff_exists_mem_Ico_Ioo_subset hx).mp hn
  have hi : StrictMonoOn f (Icc a x) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
      (hc.mono fun _ ht => ha.1.trans ht.1)
    rw [interior_Icc]
    intro t ht
    have htp := ha.1.trans_lt ht.1
    rw [(hd t htp).deriv]
    exact mul_pos (hw t htp) (has ht)
  exact ⟨a, ha, hi (left_mem_Icc.mpr ha.2.le) (right_mem_Icc.mpr ha.2.le) ha.2⟩

theorem negative_factor_at_return (hc : ContinuousOn f (Ici 0))
    (hd : ∀ t : ℝ, 0 < t → HasDerivAt f (w t * D t) t)
    (hw : ∀ t : ℝ, 0 < t → 0 < w t)
    (hD : ∀ t : ℝ, 0 < t → ContinuousAt D t)
    (hneg : ∀ t : ℝ, 0 < t → f t ≤ f 0 → D t = 0 → deriv D t < 0)
    {x : ℝ} (hx : 0 < x) (he : f x = f 0) : D x < 0 := by
  by_contra! hxD
  obtain ⟨a, ha, hfa⟩ := left_drop_of_factor hc hd hw hD hx hxD (hneg x hx he.le)
  obtain ⟨u, hu, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hx.le)
    (hc.mono Icc_subset_Ici_self)
  have hlow : f u < f x := (isMinOn_iff.mp hmin a ⟨ha.1, ha.2.le⟩).trans_lt hfa
  have hu0 : 0 < u := lt_of_le_of_ne hu.1 fun hh => (hlow.trans_eq he).ne (congrArg f hh.symm)
  have hux : u < x := lt_of_le_of_ne hu.2 fun hh => hlow.ne (congrArg f hh)
  have hDu := (mul_eq_zero.mp ((hmin.isLocalMin (Icc_mem_nhds hu0 hux)).hasDerivAt_eq_zero
    (hd u hu0))).resolve_left (hw u hu0).ne'
  obtain ⟨v, hv, hvu⟩ := left_drop_of_factor hc hd hw hD hu0 hDu.ge
    (hneg u hu0 (hlow.trans_eq he).le)
  exact not_le_of_gt hvu (isMinOn_iff.mp hmin v ⟨hv.1, (hv.2.trans hux).le⟩)


/-- The local score test is needed only on the contact locus in (crossfive).
The strict derivative inequality need not hold throughout the interval. -/
theorem secant_contact_reduction {k m c d : ℝ → ℝ} {β x : ℝ} (hb : 0 < β)
    (h0 : k 0 = 0) (hk : ∀ t : ℝ, 0 ≤ t → HasDerivAt k (m t) t)
    (hm : ∀ t : ℝ, 0 ≤ t → HasDerivAt m (c t) t)
    (hc : ∀ t : ℝ, 0 < t → HasDerivAt c (d t) t)
    (hp : ∀ t : ℝ, 0 < t → 0 < m t)
    (htest : ∀ t : ℝ, 0 < t → c t = β*(m t)^2 →
      log (1 + β*t*m t) / β ≤ k t → m t * d t < 2*(c t)^2)
    (hx : 0 < x) (he : secantNumerator k m β x = 0) : c x < β*(m x)^2 := by
  let D := fun t => c t - β*(m t)^2
  let w := fun t => β * t * exp (-β * k t)
  have hdc (t : ℝ) (ht : 0 < t) :
      HasDerivAt D (d t - β * (2 * m t * c t)) t := by
    simpa [D] using (hc t ht).sub (((hm t ht.le).pow 2).const_mul β)
  have hf : ContinuousOn (secantNumerator k m β) (Ici 0) :=
    fun t ht => (secantNumerator_hasDeriv (hk t ht) (hm t ht) β).continuousAt.continuousWithinAt
  have hz : secantNumerator k m β 0 = 0 := by simp [secantNumerator, h0]
  apply sub_neg.mp
  apply negative_factor_at_return (D := D) (w := w) hf
    (fun t ht => secantNumerator_hasDeriv (hk t ht.le) (hm t ht.le) β)
    (fun t ht => by unfold w; positivity) (fun t ht => (hdc t ht).continuousAt) _ hx
    (he.trans hz.symm)
  intro t ht hft hDt
  have hmt := hp t ht
  have hct : c t = β*(m t)^2 := sub_eq_zero.mp hDt
  have hkt : log (1 + β*t*m t) / β ≤ k t := by
    rw [hz, secantNumerator, sub_nonpos, neg_mul, exp_neg, inv_mul_eq_div,
      div_le_iff₀ (exp_pos _), one_mul] at hft
    rw [div_le_iff₀ hb, mul_comm (k t)]
    exact (log_le_iff_le_exp (by positivity)).mpr hft
  have hi := htest t ht hct hkt
  rw [(hdc t ht).deriv]
  apply sub_neg.mpr
  apply lt_of_mul_lt_mul_left _ hmt.le
  rw [hct] at hi ⊢
  linarith

end Selection
